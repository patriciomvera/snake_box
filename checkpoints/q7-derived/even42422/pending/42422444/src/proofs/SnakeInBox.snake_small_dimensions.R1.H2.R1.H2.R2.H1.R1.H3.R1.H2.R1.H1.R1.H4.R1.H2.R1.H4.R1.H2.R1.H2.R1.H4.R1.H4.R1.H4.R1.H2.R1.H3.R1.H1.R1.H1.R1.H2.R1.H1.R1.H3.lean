import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s33250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 17247830084) (lf 57349)) (node (lf 3557072901) (lf 7526983229984559317008) (lf 1125981278890917908) (lf 3557072901)) (node (lf 42336231399437) (lf 7379454321087469649950) (lf 1126030756914511976) (lf 42336231399437)) (node (lf 1892547) (lf 9372080995515052818484) (lf 1892547) (lf 1892547))) (node (node (lf 24740152582155) (lf 3293509) (lf 5460866824533992112136) (lf 24740152582155)) (node (lf 11879686289) (lf 7526974227183351070744) (lf 1107967979624923158) (lf 11879686289)) (node (lf 14027399313) (lf 7527055300772736909352) (lf 14027399313) (lf 14027399313)) (node (lf 140203907735787) (lf 1144046259230720112) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252850312) (lf 3506553) (lf 9076473701182937939980) (lf 7674638256168252850312)) (node (lf 4094074925) (lf 918836588766134296) (lf 1107994367903711268) (lf 4094074925)) (node (lf 135804653068487) (lf 7527082324569524437036) (lf 135804653068487) (lf 135804653068487)) (node (lf 1684415537855774774) (lf 137449759055994) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 963870386419851410) (lf 918841537910636588) (lf 1062927584633061390) (lf 963870386419851410)) (node (lf 1630403) (lf 837764099160244252) (lf 108858631045188) (lf 1630403)) (node (lf 6241820749) (lf 8043735274921919152174) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245805) (lf 2416189466) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2483134469) (lf 3244315) (lf 1062958372368515142) (lf 2483134469)) (node (lf 101166882300040) (lf 7822194185559232315408) (lf 9003074038853966594068) (lf 101166882300040)) (node (lf 1062970472298815628) (lf 8855220868584682405918) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16040911047) (lf 8043699250522946633782) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3457357) (lf 675614713312362504) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 7822131139562495524888) (lf 134148203626522) (lf 93091568025198314593337364)) (node (lf 8929206034056095482002) (lf 7822239234749645635624) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9372026984762365821102) (lf 9372026963314640552008) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 115458788458643) (lf 3383707) (lf 1107962482066227212) (lf 115458788458643)) (node (lf 9298010295745849426076) (lf 8043699234030272217112) (lf 130849266532388) (lf 9298010295745849426076)) (node (lf 5973385241) (lf 963872586382098476) (lf 5973385241) (lf 5973385241)) (node (lf 9372058511608756486326) (lf 891789700690919436) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10404368996933625331722) (lf 954873085252239432) (lf 8707773007988211138574) (lf 10404368996933625331722)) (node (lf 47834057990151) (lf 7896017197248293535772) (lf 1108000964973576260) (lf 47834057990151)) (node (lf 1826911) (lf 7527091336166825705524) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186097745982) (lf 141303216979994) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 22541666230281) (lf 3506473) (lf 1157559258209747018) (lf 22541666230281)) (node (lf 129754989985965) (lf 8855247882485865283600) (lf 1098960780235407382) (lf 129754989985965)) (node (lf 131405532717255) (lf 954865386187816990) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 1135017069743407176) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387275) (lf 3424599) (lf 909801896485994504) (lf 96216999387275)) (node (lf 12416639127) (lf 9371702677753190219800) (lf 1126010965704917018) (lf 12416639127)) (node (lf 1098999269854716114) (lf 7600977385056530694184) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16846332147) (lf 9372062994310682837068) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136348821) (lf 878287699444989976) (lf 1071933684510654476) (lf 117110136348821)) (node (lf 17114325167) (lf 9371909843336049639448) (lf 115454224400434) (lf 17114325167)) (node (lf 51133398278171) (lf 9371873825534146887724) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410180837560) (lf 88520216346638) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 990879889489035404) (lf 1144046259834699888) (lf 81368424071188) (lf 990879889489035404)) (node (lf 57729259986953) (lf 1116994972639232028) (lf 1126035154961088580) (lf 57729259986953)) (node (lf 17114587351) (lf 7527172400960118521908) (lf 17114587351) (lf 17114587351)) (node (lf 1056893) (lf 10805379108) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1138699) (lf 3277107) (lf 141303216980072) (lf 1138699)) (node (lf 1071961176731410574) (lf 8855364976076177129488) (lf 1098960780235669526) (lf 1071961176731410574)) (node (lf 5436465225) (lf 7896161313535881281566) (lf 5436465225) (lf 5436465225)) (node (lf 139104396091565) (lf 981901279482298452) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854089) (lf 3309935) (lf 9076743914961557405704) (lf 26939175854089)) (node (lf 12416639145) (lf 9297942723055982067736) (lf 137447141163044) (lf 12416639145)) (node (lf 65426780905495) (lf 8855401018067335692328) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028053) (lf 9371909876321398472788) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84023517438318590189256710) (lf 878294296917508126) (lf 8781713105571002810380) (lf 84023517438318590189256710)) (node (lf 1564861) (lf 8855148809891132719132) (lf 1107996566926999602) (lf 1564861)) (node (lf 138003542139083) (lf 9150395804158429397038) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578660539) (lf 1098959680723755028) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 999903581619609742) (lf 5829873768000938803216) (lf 909808493555761172) (lf 999903581619609742)) (node (lf 1486230763086635018) (lf 9371873816738053865500) (lf 9076743951245441122378) (lf 1486230763086635018)) (node (lf 1827033) (lf 9150512901047276126260) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 115454224252961) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3211543) (lf 134148203773985) (lf 155655)) (node (lf 15503646895) (lf 7379454313390888255504) (lf 909808495569223700) (lf 15503646895)) (node (lf 100344827939109294114947140) (lf 9150341752166807830558) (lf 9224480052113669275756) (lf 100344827939109294114947140)) (node (lf 133056612319426) (lf 954865387798429750) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 42334217707533) (lf 3260743) (lf 630578721601978376) (lf 42334217707533)) (node (lf 16174686353) (lf 8043483061248158040088) (lf 108856349065242) (lf 16174686353)) (node (lf 50033618231379) (lf 9371729708147047514152) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192058031) (lf 9371864833728054919240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812111379) (lf 3244411) (lf 909804095509053452) (lf 1812111379)) (node (lf 8389107757) (lf 981886983549435928) (lf 1062960569982205988) (lf 8389107757)) (node (lf 8191327264458147414166) (lf 9150395803058917769260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672231) (lf 141296371531784) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 84628054252200188107210760) (lf 107214867431476) (lf 1125977980355772430) (lf 84628054252200188107210760)) (node (lf 5167980613) (lf 7895981168451274506268) (lf 1107994367903711300) (lf 5167980613)) (node (lf 6241755165) (lf 8043744282121173909550) (lf 6241755165) (lf 6241755165)) (node (lf 139105067049149) (lf 17247535130) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 1098987168514752545) (lf 4630814725)) (node (lf 19998818314) (lf 6641611572038928285712) (lf 82465788215318) (lf 19998818314)) (node (lf 43435743043599) (lf 7379508364282998194206) (lf 43435743043599) (lf 43435743043599)) (node (lf 1892551) (lf 7896161326730020814902) (lf 1892551) (lf 1892551))) (node (node (lf 918828892453707914) (lf 3457359) (lf 74773770223624) (lf 918828892453707914)) (node (lf 103366442524820) (lf 9150296712871999160344) (lf 6979878938) (lf 103366442524820)) (node (lf 46734814781461) (lf 918836589839876136) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129454063665) (lf 9298086866831360507980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 46731190542357) (lf 3506559) (lf 909804095509250060) (lf 46731190542357)) (node (lf 8523341879) (lf 7896134288639582126104) (lf 1071986461069115428) (lf 8523341879)) (node (lf 14564384981) (lf 1144016571477245996) (lf 14564384981) (lf 14564384981)) (node (lf 66528306077753) (lf 1157555955514064908) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 33537051025429) (lf 954875284275494988) (lf 9224470993237368012814) (lf 33537051025429)) (node (lf 118211393167559) (lf 837769596718465052) (lf 134148204068932) (lf 118211393167559)) (node (lf 6376087583) (lf 9297978767246163886132) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889919) (lf 141304022384666) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 79790579942186610048679940) (lf 3260715) (lf 115457378811986) (lf 79790579942186610048679940)) (node (lf 1062952877965025420) (lf 981886983012565008) (lf 909809593067388950) (lf 1062952877965025420)) (node (lf 131405532717199) (lf 1116994972773449758) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389533805) (lf 963882482926272588) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198713999) (lf 3490139) (lf 1071931485487251464) (lf 113811198713999)) (node (lf 16577388695) (lf 7379472332187444281368) (lf 135247849914394) (lf 16577388695)) (node (lf 1098999269653364884) (lf 9371864816135868874792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315731) (lf 8855392031758801862734) (lf 16846315731) (lf 16846315731))) (node (node (lf 954862087519248530) (lf 900827138058944536) (lf 7453376395475658784780) (lf 954862087519248530)) (node (lf 516145) (lf 9372080980121890029592) (lf 134148203774002) (lf 516145)) (node (lf 67626341195859) (lf 9298113870836938735660) (lf 67626341195859) (lf 67626341195859)) (node (lf 207816020156506) (lf 1157562552718147598) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 1302559) (lf 6198790635077291409424) (lf 1107966880112656404) (lf 1302559)) (node (lf 99135164195684672269221896) (lf 7822320292945868685340) (lf 9002920943954426413126) (lf 99135164195684672269221896)) (node (lf 17114587295) (lf 8043681235024925491252) (lf 17114587295) (lf 17114587295)) (node (lf 2105597) (lf 141303216980004) (lf 2105597) (lf 2105597)))) (node (node (node (lf 5033271307) (lf 3424565) (lf 1157555961956515948) (lf 5033271307)) (node (lf 7583703087) (lf 8043744265628499492880) (lf 9224263832052555104278) (lf 7583703087)) (node (lf 5436448785) (lf 9298122870339612098590) (lf 5436448785) (lf 5436448785)) (node (lf 1135039063399415980) (lf 1144030866067931220) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 82208726765350394861289480) (lf 3482023) (lf 639588117464072204) (lf 82208726765350394861289480)) (node (lf 12416622745) (lf 7527082313574408159256) (lf 6979878948) (lf 12416622745)) (node (lf 103367511432038939215052822) (lf 9298239969427482083368) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982863572) (lf 9372081013107238862932) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 100615582834835) (lf 107214867251230) (lf 666610812592488462) (lf 100615582834835)) (node (lf 2105535) (lf 6346436651858344083484) (lf 1071972167417741362) (lf 2105535)) (node (lf 138003407855819) (lf 1080966176828162094) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034554964132026) (lf 88520752660502) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 270365) (lf 837755302261784592) (lf 1071938082557018132) (lf 270365)) (node (lf 113813212455051) (lf 9298113862040845713436) (lf 1126010965705162826) (lf 113813212455051)) (node (lf 1810649) (lf 8043735278220454035508) (lf 1810649) (lf 1810649)) (node (lf 3514795) (lf 141303216980018) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3375385) (lf 141303753916484) (lf 1597579)) (node (lf 15436529838) (lf 7895963147455695224848) (lf 9224281845351552991252) (lf 15436529838)) (node (lf 114912724082829) (lf 7527046288075924013086) (lf 114912724082829) (lf 114912724082829)) (node (lf 860197) (lf 1116994974384062518) (lf 860197) (lf 860197))) (node (node (lf 95117487743115) (lf 3490121) (lf 639585918440816648) (lf 95117487743115)) (node (lf 168228903346194) (lf 6346391613663047041048) (lf 129749620129818) (lf 168228903346194)) (node (lf 120410953392339) (lf 7600869298665473605672) (lf 120410953392339) (lf 120410953392339)) (node (lf 140203773485263) (lf 7896161336625625464904) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3422740499) (lf 3375485) (lf 76969169682444) (lf 3422740499)) (node (lf 12685107357) (lf 1144016570135068696) (lf 1126010965704917028) (lf 12685107357)) (node (lf 9076798001593970114710) (lf 7527091331768779194412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 639588115115261964) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6789122479188201341064) (lf 981891933230809140) (lf 945833992576860174) (lf 6789122479188201341064)) (node (lf 4899512325) (lf 7600842270470639566876) (lf 1071967769371164740) (lf 4899512325)) (node (lf 16980353243) (lf 9298140893534214635566) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345000124) (lf 115454224113690) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 1157540566511796298) (lf 1543626759)) (node (lf 3020201997) (lf 9371729694952907980816) (lf 82466727821334) (lf 3020201997)) (node (lf 61028197523471) (lf 9150395795362336374814) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528037642313) (lf 9298140897932261146678) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789811215) (lf 3277139) (lf 909801896485879816) (lf 43432789811215)) (node (lf 1098981675520925844) (lf 6420223625954293252120) (lf 135247849619482) (lf 1098981675520925844)) (node (lf 102762089264516544363790356) (lf 1144016571208810536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 9371900864724097204300) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86321931657363) (lf 878288798419763216) (lf 1071933684510507020) (lf 86321931657363)) (node (lf 12819325111) (lf 7896161310237346398232) (lf 1099009158747635748) (lf 12819325111)) (node (lf 14564368585) (lf 9298059827641410191404) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554777) (lf 141296773840910) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51131384569883) (lf 1144026468625399884) (lf 675621312529612820) (lf 51131384569883)) (node (lf 1035941177416278210) (lf 9297978754052024352796) (lf 1099008059235991620) (lf 1035941177416278210)) (node (lf 8523604047) (lf 927843789899939892) (lf 8523604047) (lf 8523604047)) (node (lf 140204310388927) (lf 8657600548) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 110511187435657) (lf 3457325) (lf 1098993765584617505) (lf 110511187435657)) (node (lf 7449600047) (lf 7600959357463881646096) (lf 1071939182068645910) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 7600959365160463040542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930605) (lf 1144026468021420108) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 3440993) (lf 909801896486141960) (lf 113811198828687)) (node (lf 3825655833) (lf 8043555118842196099096) (lf 108856349179940) (lf 3825655833)) (node (lf 65426915254295) (lf 8855364989270316662824) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727597867061) (lf 9298122896727891165262) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650343447) (lf 981891931351760920) (lf 909804097522712588) (lf 30238650343447)) (node (lf 499761) (lf 6641539521041959993372) (lf 108858631045170) (lf 499761)) (node (lf 67626072694859) (lf 9371909854331165917228) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067229403) (lf 81372518055956) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 34636696870927) (lf 837753103238496272) (lf 945837291111481364) (lf 34636696870927)) (node (lf 119310502125705) (lf 9371846795140289593372) (lf 9076743949046417866822) (lf 119310502125705)) (node (lf 761937) (lf 7822338320538517733428) (lf 761937) (lf 761937)) (node (lf 3195139) (lf 135250735710244) (lf 3195139) (lf 3195139)))) (node (node (node (lf 221195) (lf 3350935) (lf 1157562559026380908) (lf 221195)) (node (lf 3288670225) (lf 5829873772398985314328) (lf 8781559988681230073878) (lf 3288670225)) (node (lf 14027448525) (lf 7379472340983537303592) (lf 14027448525) (lf 14027448525)) (node (lf 1957999) (lf 1135024766324801622) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 3252619) (lf 666609715228344332) (lf 79724190736521)) (node (lf 16711622809) (lf 9297969744653746339864) (lf 135247849619492) (lf 16711622809)) (node (lf 135804250415303) (lf 7527055302971760164908) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982617780) (lf 9372081014206750490710) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782161559) (lf 963877533244899358) (lf 675618016410648590) (lf 118209782161559)) (node (lf 2105533) (lf 7527028272577902870556) (lf 130849266532402) (lf 2105533)) (node (lf 1126021967399051466) (lf 7822320302841473335342) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 68727732084829) (lf 891795198249058326) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1319069) (lf 7895909104260166680592) (lf 891794094777991188) (lf 1319069)) (node (lf 8634058124478226456770) (lf 9371909845535072895004) (lf 1098993765584797778) (lf 8634058124478226456770)) (node (lf 1777873) (lf 8043744285419708792884) (lf 1777873) (lf 1777873)) (node (lf 3211529) (lf 108860308766788) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1409359877) (lf 3490073) (lf 1157536168196784198) (lf 1409359877)) (node (lf 10920940896786848227336) (lf 6641602564839673528336) (lf 9076743921558627172372) (lf 10920940896786848227336)) (node (lf 130306155323533) (lf 9371720695450234617886) (lf 130306155323533) (lf 130306155323533)) (node (lf 958533) (lf 9298059833138968330294) (lf 958533) (lf 958533))) (node (node (lf 112711552835723) (lf 3260747) (lf 7305577260705321746440) (lf 112711552835723)) (node (lf 64324987412501) (lf 837756402310299672) (lf 137447141048346) (lf 64324987412501)) (node (lf 8929206034056162730178) (lf 9371756729744811786280) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140203773255855) (lf 8855401035659521736776) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5570453523) (lf 3473789) (lf 945832893064970252) (lf 5570453523)) (node (lf 16980091061) (lf 8043681219631762702360) (lf 1098993765584617508) (lf 16980091061)) (node (lf 8120901719) (lf 900822191598796844) (lf 8120901719) (lf 8120901719)) (node (lf 140204310192311) (lf 76968028749836) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7969822190145161560200) (lf 116561320296532) (lf 1107963581578117134) (lf 7969822190145161560200)) (node (lf 11953868503918762827780) (lf 837768497206820892) (lf 115455700910148) (lf 11953868503918762827780)) (node (lf 14832803997) (lf 9372062977818008420398) (lf 14832803997) (lf 14832803997)) (node (lf 69827243729007) (lf 17247830042) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 40133315338247) (lf 3375401) (lf 1157554860163170378) (lf 40133315338247)) (node (lf 90673421238059478307602444) (lf 7600869285471334072336) (lf 945838390623109142) (lf 90673421238059478307602444)) (node (lf 114912858300615) (lf 9297978755151535980574) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040960235) (lf 954873084648259656) (lf 16040960235) (lf 16040960235))) (node (node (lf 81604190059559036492267526) (lf 3424597) (lf 1107960283042971656) (lf 81604190059559036492267526)) (node (lf 65425170161715) (lf 7527028270378879615000) (lf 108858631045146) (lf 65425170161715)) (node (lf 119311307530389) (lf 7896107275837910876200) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445818464107209818288) (lf 8855419052257054507084) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117110136283283) (lf 107214867136528) (lf 909804095509397516) (lf 117110136283283)) (node (lf 12819292335) (lf 9371900836136794882072) (lf 1126034055449444388) (lf 12819292335)) (node (lf 14564270233) (lf 7896125292435443646508) (lf 14564270233) (lf 14564270233)) (node (lf 1153058410315284696) (lf 141296774184974) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121506572181645) (lf 1144030866671910996) (lf 8781325800401094754324) (lf 121506572181645)) (node (lf 44535120453701) (lf 954865386053599260) (lf 1108016358136594500) (lf 44535120453701)) (node (lf 14967070927) (lf 1080966177230815284) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099197104318) (lf 141300800765988) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 109961364504713) (lf 3506479) (lf 129749620686881) (lf 109961364504713)) (node (lf 16040468655) (lf 9371846788543219826704) (lf 945838390623371286) (lf 16040468655)) (node (lf 8781650092566125265038) (lf 8855337962174994251806) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792233005) (lf 1117005969768775758) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927837191354318991) (lf 3539297) (lf 7748524298456525225992) (lf 927837191354318991)) (node (lf 8120639541) (lf 837765198403452952) (lf 129749620244516) (lf 8120639541)) (node (lf 47834326425623) (lf 8043735271623384268840) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104933028083) (lf 9372081009808703979598) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 47830836371463) (lf 107214867234844) (lf 8707809035685718540300) (lf 47830836371463)) (node (lf 1056825) (lf 7600770212876601507868) (lf 945866977925742642) (lf 1056825)) (node (lf 104576584825608357357961290) (lf 9298276000423524368428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204578857179) (lf 945837291111456788) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 86441664369572614550765582) (lf 7822104113566684741648) (lf 1098959680723779604) (lf 86441664369572614550765582)) (node (lf 118761216090248) (lf 9298077833243826683932) (lf 1107994367903989830) (lf 118761216090248)) (node (lf 729121) (lf 9371864822732938641460) (lf 729121) (lf 729121)) (node (lf 3285391) (lf 17247535154) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13624254603) (lf 3473729) (lf 1157562559160598638) (lf 13624254603)) (node (lf 11879702697) (lf 6641530511643681980440) (lf 8781596017478249103382) (lf 11879702697)) (node (lf 14027432137) (lf 7895981175048344272936) (lf 14027432137) (lf 14027432137)) (node (lf 69826438094895) (lf 1135026965348057178) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97316510998665) (lf 3408249) (lf 675616912335618060) (lf 97316510998665)) (node (lf 137451705696443) (lf 7600878297068635340824) (lf 108858631045156) (lf 137451705696443)) (node (lf 122609976631447) (lf 9371729710346070769708) (lf 122609976631447) (lf 122609976631447)) (node (lf 69826975031351) (lf 9372063014101892137072) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 819742003801809042) (lf 918841537642201128) (lf 78069889269774) (lf 819742003801809042)) (node (lf 1450145) (lf 8043537106642709839900) (lf 1126030756914511922) (lf 1450145)) (node (lf 6241869909) (lf 8855364992568851546158) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658419772) (lf 141297311350806) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 24741763391493) (lf 6346391609265000529936) (lf 1062930883168206868) (lf 24741763391493)) (node (lf 8634058124478159274122) (lf 6346436652957855711262) (lf 1071986461069115496) (lf 8634058124478159274122)) (node (lf 1712289) (lf 9298140896832749518900) (lf 1712289) (lf 1712289)) (node (lf 3293455) (lf 115457378631748) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 129749620391969) (lf 90117)) (node (lf 12282355881) (lf 7822131135164449013776) (lf 7748524305053594992660) (lf 12282355881)) (node (lf 59928551710733) (lf 7527028273677414498334) (lf 1108019656671527016) (lf 59928551710733)) (node (lf 1990891) (lf 900822192269885494) (lf 1990891) (lf 1990891))) (node (node (lf 24740152582149) (lf 3342661) (lf 630578717038575624) (lf 24740152582149)) (node (lf 16174686381) (lf 7600761203478323494936) (lf 9224434968838395494422) (lf 16174686381)) (node (lf 16174948497) (lf 7600842277067709333544) (lf 16174948497) (lf 16174948497)) (node (lf 132507192090831) (lf 1135043458022473848) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638256168252833928) (lf 3539321) (lf 76968230076428) (lf 7674638256168252833928)) (node (lf 4094074909) (lf 927843788020891672) (lf 1126008766681628708) (lf 4094074909)) (node (lf 122609976533143) (lf 7822230229749414133804) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672243) (lf 74769206878216) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1253401) (lf 954870334929666092) (lf 1071934784022020110) (lf 1253401)) (node (lf 1663171) (lf 7379472334386467536924) (lf 1062958370958917700) (lf 1663171)) (node (lf 8389369941) (lf 9150539919346505515054) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245789) (lf 10804822042) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630618117) (lf 3277083) (lf 1157554859894734918) (lf 4630618117)) (node (lf 3154485259) (lf 7895981161854204739600) (lf 9076861015148939018260) (lf 3154485259)) (node (lf 1695823) (lf 9297942726354516951070) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 9298077847537477845046) (lf 1958119) (lf 1958119))) (node (node (lf 774704907479523466) (lf 3490125) (lf 675614714251886600) (lf 774704907479523466)) (node (lf 93091568025196665124454420) (lf 7895918115857467949080) (lf 108856349327386) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 7896026211044618059816) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 9372062992111659581512) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1220629) (lf 3408255) (lf 1125976880844144652) (lf 1220629)) (node (lf 1564735) (lf 9298077831044803428376) (lf 134148204068900) (lf 1564735)) (node (lf 8120901705) (lf 981886984891613228) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 1157533965281181708) (lf 2039929) (lf 2039929))) (node (node (lf 10404368998033136959498) (lf 963880284506996808) (lf 9002956941965119864846) (lf 10404368998033136959498)) (node (lf 1468216364308684806) (lf 8043591149838238384156) (lf 1126015363751493700) (lf 1468216364308684806)) (node (lf 6376087639) (lf 7600878312461798129716) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711701987074490430) (lf 134148203487258) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40133852274697) (lf 3522857) (lf 1157560357721391178) (lf 40133852274697)) (node (lf 129754184654988) (lf 9371756716550672252944) (lf 1107967979624366102) (lf 129754184654988)) (node (lf 113813078204559) (lf 963872585442574366) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 1144024268998164552) (lf 16846250187) (lf 16846250187))) (node (node (lf 113809185431691) (lf 3473751) (lf 945830694041829384) (lf 113809185431691)) (node (lf 16577405111) (lf 6641602569237720039448) (lf 115455700910106) (lf 16577405111)) (node (lf 990910679573217428) (lf 7822338313941447966760) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16443662547) (lf 9372081008709192351820) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733705035423890) (lf 878288798956634136) (lf 1098955282677530636) (lf 810733705035423890)) (node (lf 17114325151) (lf 9298140881439586730008) (lf 6979878962) (lf 17114325151)) (node (lf 51133398212635) (lf 7896161321232462676012) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 141296774479886) (lf 2056315) (lf 2056315))) (node (node (lf 990895282853224596) (lf 1144052856904466556) (lf 81370839990292) (lf 990895282853224596)) (node (lf 57729796874309) (lf 1135009371148746780) (lf 7748542346939895201862) (lf 57729796874309)) (node (lf 14967038111) (lf 7600959377255090946100) (lf 14967038111) (lf 14967038111)) (node (lf 1056889) (lf 17247830052) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1006739467) (lf 3309875) (lf 141303753916520) (lf 1006739467)) (node (lf 1450033) (lf 7896161305839299887120) (lf 1107967979624628246) (lf 1450033)) (node (lf 7583965263) (lf 8043735266125826129950) (lf 7583965263) (lf 7583965263)) (node (lf 132507057627309) (lf 1080980471284629588) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898505) (lf 3342703) (lf 9224317867551502254088) (lf 44531361898505)) (node (lf 12416639129) (lf 6715425574329711493144) (lf 108856349327396) (lf 12416639129)) (node (lf 103367511432038939215151174) (lf 9298122875837170237480) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028021) (lf 9298140914424935563348) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84023517546404981246148614) (lf 878296495940796446) (lf 9076861010750892507148) (lf 84023517546404981246148614)) (node (lf 1564857) (lf 9150296715071022415900) (lf 1126010965704917042) (lf 1564857)) (node (lf 122610245066955) (lf 9371756733043346669614) (lf 122610245066955) (lf 122610245066955)) (node (lf 9372081034555501134042) (lf 1125988427461771284) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 8191210140627843072142) (lf 6198808649475800924176) (lf 945837291111596052) (lf 8191210140627843072142)) (node (lf 1486237360156401674) (lf 7896161312436369653788) (lf 1062960569982451786) (lf 1486237360156401674)) (node (lf 1827025) (lf 9298086853637220974644) (lf 1827025) (lf 1827025)) (node (lf 3416479) (lf 141301337702450) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3227927) (lf 134151224066116) (lf 155659)) (node (lf 126456052433064) (lf 7527028265980833103888) (lf 8707773011286746021908) (lf 126456052433064)) (node (lf 100344827939109294114947084) (lf 6420241643651337650206) (lf 9224480053213180903534) (lf 100344827939109294114947084)) (node (lf 893033) (lf 963872587053187126) (lf 893033) (lf 893033))) (node (node (lf 24740957888517) (lf 3293511) (lf 9002641686692668473352) (lf 24740957888517)) (node (lf 1378131176279400466) (lf 9297861658262689251352) (lf 111055640756250) (lf 1378131176279400466)) (node (lf 1522263958689046546) (lf 6715425583125804515368) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 140203907735759) (lf 7822347338732888768584) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3422724115) (lf 3277179) (lf 945832893064888332) (lf 3422724115)) (node (lf 8389107741) (lf 1080966175351767064) (lf 1071967769371164708) (lf 8389107741)) (node (lf 9076798002144061571222) (lf 9297969755648862617644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672215) (lf 1157533965012746248) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107194376) (lf 900827139937992756) (lf 78069889384462) (lf 84628054252200188107194376)) (node (lf 42336097181701) (lf 8043555121041219354652) (lf 1126008766681628740) (lf 42336097181701)) (node (lf 8389369885) (lf 9298122879135705120814) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527069) (lf 108856349040666) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 1157560357452955718) (lf 1006706695)) (node (lf 1417261) (lf 7379481334988652527632) (lf 82467935698966) (lf 1417261)) (node (lf 52232104534031) (lf 7822230222052832739358) (lf 52232104534031) (lf 52232104534031)) (node (lf 8121098345) (lf 9298113876334496874550) (lf 8121098345) (lf 8121098345))) (node (node (lf 918828892453732493) (lf 3539279) (lf 74770146426888) (lf 918828892453732493)) (node (lf 134153036562613) (lf 9297870665461944008728) (lf 129749620391962) (lf 134153036562613)) (node (lf 64327135158293) (lf 927843789094633512) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991998988336) (lf 7896161338824648720460) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 46732801155093) (lf 3539327) (lf 945832893065084940) (lf 46732801155093)) (node (lf 4228243487) (lf 8855364980474223640600) (lf 1099008059235991588) (lf 4228243487)) (node (lf 14564384969) (lf 7527172396562072010796) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 1157560353560641548) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237069845) (lf 963882483530252364) (lf 675621309711040532) (lf 51129237069845)) (node (lf 127008023109831) (lf 7379517370382741323804) (lf 135247849914436) (lf 127008023109831)) (node (lf 6376054863) (lf 9371765743541136310324) (lf 6376054863) (lf 6376054863)) (node (lf 140204578824415) (lf 17247387684) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 79791760605864921497911300) (lf 3309867) (lf 141301337882706) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 1080966174814896144) (lf 945838390623223830) (lf 1433647)) (node (lf 131406606491847) (lf 1135009371282964510) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584194637) (lf 981896881435787340) (lf 7584194637) (lf 7584194637))) (node (node (lf 96217938911371) (lf 3318163) (lf 1107960283043086344) (lf 96217938911371)) (node (lf 1107989974287310998) (lf 7527046284777389129752) (lf 1108015258624950298) (lf 1107989974287310998)) (node (lf 1098999269854716052) (lf 7822347321140702724136) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1126035163149394130) (lf 9150539936938691559502) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 954862087519273109) (lf 918841536568459288) (lf 8707754992490189996044) (lf 954862087519273109)) (node (lf 516129) (lf 6198817663272125448220) (lf 135247849619506) (lf 516129)) (node (lf 52232909905947) (lf 9371900847131911159852) (lf 52232909905947) (lf 52232909905947)) (node (lf 207816154374234) (lf 88520618442772) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 17044242358287) (lf 6346364587667236257808) (lf 81367216193556) (lf 17044242358287)) (node (lf 99135754527527676485877768) (lf 7896107269240841109532) (lf 9224281872839343685702) (lf 99135754527527676485877768)) (node (lf 778333) (lf 8855337974269622157364) (lf 778333) (lf 778333)) (node (lf 2105593) (lf 134151224066084) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1812062219) (lf 3506485) (lf 1157560360003092588) (lf 1812062219)) (node (lf 3288703017) (lf 9298122862643030704144) (lf 7748542320551616135190) (lf 3288703017)) (node (lf 7583965257) (lf 9372080983420424912926) (lf 7583965257) (lf 7583965257)) (node (lf 1080994218401956012) (lf 981902378993926230) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 7453124193896525578252) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 7822230218754297856024) (lf 129749620391972) (lf 16711622837)) (node (lf 119311441748167) (lf 9372026945722454507560) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982863540) (lf 8855419057754612645974) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118207768879251) (lf 900827138461597726) (lf 8707529813608332689422) (lf 118207768879251)) (node (lf 1548473) (lf 6641584557038233780252) (lf 1098993765584617522) (lf 1548473)) (node (lf 9224371956933029675210) (lf 1135009372356706350) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 141297310908438) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270361) (lf 7379400270195359711248) (lf 1098959680723894292) (lf 270361)) (node (lf 120410282221707) (lf 9371900838335818137628) (lf 8781713139655863271498) (lf 120410282221707)) (node (lf 1810641) (lf 9150539922645040398388) (lf 1810641) (lf 1810641)) (node (lf 3547567) (lf 135247849472033) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597587) (lf 3408153) (lf 137449758998596) (lf 1597587)) (node (lf 1384489) (lf 9297915697060171284496) (lf 945837292588253204) (lf 1384489)) (node (lf 130306960629963) (lf 7600833264370896437278) (lf 130306960629963) (lf 130306960629963)) (node (lf 958573) (lf 1135009372893577270) (lf 958573) (lf 958573))) (node (node (lf 112709673787531) (lf 3539273) (lf 666607514057605128) (lf 112709673787531)) (node (lf 1482805) (lf 6420178589958019465240) (lf 130849265975322) (lf 1482805)) (node (lf 118211795902611) (lf 7822230227550390878248) (lf 118211795902611) (lf 118211795902611)) (node (lf 140203773485231) (lf 8855392028460266979400) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5570224147) (lf 3391869) (lf 76970377641996) (lf 5570224147)) (node (lf 16980091067) (lf 7600959361861928157208) (lf 115455700910116) (lf 16980091067)) (node (lf 1777753) (lf 7822239236948668891180) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 1157503178955145228) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7969714099905612644488) (lf 1144021519816441908) (lf 78072305451022) (lf 7969714099905612644488)) (node (lf 5704884293) (lf 8855220867485170778140) (lf 1098989367538040900) (lf 5704884293)) (node (lf 14832853149) (lf 9371927869829187059758) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513899808129212) (lf 115457378631706) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 111061479784522) (lf 4764852231)) (node (lf 7315234853) (lf 837768496401514512) (lf 82467935780886) (lf 7315234853)) (node (lf 100949364644900102929465414) (lf 837769596852682782) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528037642281) (lf 9372026953419035902006) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 43433863553039) (lf 3293523) (lf 945830694041714696) (lf 43433863553039)) (node (lf 1499191) (lf 6641584554839210524696) (lf 137447141310490) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 7527172394363048755240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 8043744298613848326220) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516071190675) (lf 878294295977984016) (lf 1107962482066341900) (lf 99516071190675)) (node (lf 12819325103) (lf 8043735262827291246616) (lf 1108016358136594468) (lf 12819325103)) (node (lf 16711885013) (lf 9371846803936382615596) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554745) (lf 78067741761550) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280084) (lf 963886881576763476) (lf 7305586274501646270484) (lf 85837127663781805736280084)) (node (lf 1035945575462789314) (lf 900822190525055004) (lf 1108015258624950340) (lf 1035945575462789314)) (node (lf 6375989279) (lf 954865387664212020) (lf 6375989279) (lf 6375989279)) (node (lf 9445881521099734106334) (lf 17247535140) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110512261177481) (lf 3506477) (lf 1157559258746617938) (lf 110512261177481)) (node (lf 7449468943) (lf 7822320286348798918672) (lf 1125982378402398230) (lf 7449468943)) (node (lf 8191291231262545068174) (lf 7822320294045380313118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722466349) (lf 954876383183142990) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908618) (lf 3473761) (lf 945830694041976840) (lf 783713206245908618)) (node (lf 8120639543) (lf 9297933715856727310360) (lf 111055640870948) (lf 8120639543)) (node (lf 65427317907539) (lf 9298086847040151207976) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528305913909) (lf 9150566958536455831630) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836387863) (lf 1135014318682636312) (lf 8707773006888699510796) (lf 47830836387863)) (node (lf 499745) (lf 837756402578735132) (lf 1071965570347876402) (lf 499745)) (node (lf 50033349713947) (lf 9298140892434703007788) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067229371) (lf 891794094777704468) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 52228882915343) (lf 7379382255796850196496) (lf 81370840072212) (lf 52228882915343)) (node (lf 118761216090310) (lf 7822338307344378200092) (lf 9224317901636362715206) (lf 118761216090310)) (node (lf 1056861) (lf 7896125296833490157620) (lf 1056861) (lf 1056861)) (node (lf 3219847) (lf 135248588226596) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033385995) (lf 3375425) (lf 1157559260625666158) (lf 5033385995)) (node (lf 7583703081) (lf 6198808653873847435288) (lf 9002920917566147346454) (lf 7583703081)) (node (lf 14027448521) (lf 7527046293573482151976) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 1144031965579558998) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697059469) (lf 3277175) (lf 7748299120674179547148) (lf 114908697059469)) (node (lf 12752224443) (lf 9371756720948718764056) (lf 137447141310500) (lf 12752224443)) (node (lf 119311441649815) (lf 7600842279266732589100) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 9372026973210245202010) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 981891931754414110) (lf 78067741704206) (lf 100615985488019)) (node (lf 1515697) (lf 7600815248872875294748) (lf 134148204068914) (lf 1515697)) (node (lf 1126020867820241098) (lf 8855337970971087274030) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727732084797) (lf 945838390623084566) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319065) (lf 8043483056850111528976) (lf 909808493555908628) (lf 1319065)) (node (lf 8043708269824413548682) (lf 9371927859933582409756) (lf 1126015363751673938) (lf 8043708269824413548682)) (node (lf 2105561) (lf 9298122882434240004148) (lf 2105561) (lf 2105561)) (node (lf 3211535) (lf 141300532297796) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 2483101701) (lf 3522841) (lf 945864778902454305) (lf 2483101701)) (node (lf 89464347826477860678565896) (lf 837764098354937872) (lf 9224317874148572020756) (lf 89464347826477860678565896)) (node (lf 1062970472298815690) (lf 837765198806106142) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 958501) (lf 9371846809433940754486) (lf 958501) (lf 958501))) (node (node (lf 95118293082253) (lf 3293515) (lf 7453151213295266594824) (lf 95118293082253)) (node (lf 31339638464533) (lf 7379409281792660979736) (lf 4563812378) (lf 31339638464533)) (node (lf 8043744303020015894674) (lf 837769597523771432) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762366017742) (lf 9298122893429356281928) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 3506557) (lf 76972793561100) (lf 10134659219)) (node (lf 12684992669) (lf 8855337958876459368472) (lf 1108000964973576228) (lf 12684992669)) (node (lf 5973401625) (lf 918836590108311596) (lf 5973401625) (lf 5973401625)) (node (lf 9372063017957968363734) (lf 141296639623180) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 50029859676187) (lf 119859855179866) (lf 1125977980356034574) (lf 50029859676187)) (node (lf 1630279) (lf 7379508363183486566428) (lf 1062964968028782660) (lf 1630279)) (node (lf 16980353229) (lf 9372080992216517935150) (lf 16980353229) (lf 16980353229)) (node (lf 69827243728959) (lf 129749620105242) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 13745036271621) (lf 3408169) (lf 1071967769371164705) (lf 13745036271621)) (node (lf 130304007577741) (lf 7822230214356251344912) (lf 82470351699990) (lf 130304007577741)) (node (lf 131405666967755) (lf 900822190659272734) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 963880283903017032) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723237347941498886) (lf 3490133) (lf 1125974681820889096) (lf 81605370723237347941498886)) (node (lf 65424633258007) (lf 7600815246673852039192) (lf 1126008766681628698) (lf 65424633258007)) (node (lf 134705007206611) (lf 8855337967672552390696) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153054011731607728) (lf 9298140910026889052236) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 99516339658901) (lf 954870333050617872) (lf 945832893065232396) (lf 99516339658901)) (node (lf 12819292319) (lf 8043744270026546003992) (lf 1126035154961088548) (lf 12819292319)) (node (lf 16711884953) (lf 8043699245025388494892) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410315284664) (lf 891790796242821134) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730837) (lf 1135024766928781398) (lf 9076473705580984451092) (lf 121508719730837)) (node (lf 57729259987013) (lf 963872585308356636) (lf 1126030756914511940) (lf 57729259987013)) (node (lf 17114587355) (lf 1116994974249844788) (lf 17114587355) (lf 17114587355)) (node (lf 9445881518900173848766) (lf 115454224138273) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 109962438246537) (lf 3522863) (lf 141303082745960) (lf 109962438246537)) (node (lf 12819226767) (lf 8043699229632225706000) (lf 82470351962134) (lf 12819226767)) (node (lf 8781650092016033906830) (lf 9150485867354883948574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091627) (lf 1135020368278290510) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 927837191354310794) (lf 3211631) (lf 909801898499457032) (lf 927837191354310794)) (node (lf 3825541145) (lf 7379481339386699038744) (lf 130849266090020) (lf 3825541145)) (node (lf 65426781003799) (lf 9298113868637915480104) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641320661) (lf 8043744303011894837332) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47832447049751) (lf 900827138327379996) (lf 8781596011980690964492) (lf 47832447049751)) (node (lf 401441) (lf 7822131141761518780444) (lf 111057654333490) (lf 401441)) (node (lf 104575551798932480008470554) (lf 9372080991117006307372) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140204578857147) (lf 945837294265974804) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 855771900802154638) (lf 7895891089861657165840) (lf 1107966880112738324) (lf 855771900802154638)) (node (lf 1663051) (lf 9371864809538799108124) (lf 1126008766681907270) (lf 1663051)) (node (lf 663585) (lf 7822347327737772490804) (lf 663585) (lf 663585)) (node (lf 3293443) (lf 108856349179937) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624270987) (lf 3506497) (lf 1108019656671526945) (lf 13624270987)) (node (lf 11879702673) (lf 6715317487938654404632) (lf 9224317875248083648534) (lf 11879702673)) (node (lf 16174948557) (lf 9371720700947792756776) (lf 16174948557) (lf 16174948557)) (node (lf 1648386740367253582) (lf 1144034164602814554) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 114908697043081) (lf 3424633) (lf 675616913275142156) (lf 114908697043081)) (node (lf 16778756283) (lf 7822239225953552613400) (lf 1062958370958917668) (lf 16778756283)) (node (lf 135804116164807) (lf 6715425585324827770924) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537923154006) (lf 9372081028500401651824) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 963857191877664914) (lf 954870334661230632) (lf 909805195020763150) (lf 963857191877664914)) (node (lf 2105521) (lf 9297915703657241051164) (lf 1126035154961088562) (lf 2105521)) (node (lf 6241869901) (lf 9150512897748741242926) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658288700) (lf 1062938032812687382) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29140078338053) (lf 6641539514444890226704) (lf 1071938082557165588) (lf 29140078338053)) (node (lf 1679437) (lf 6641584558137745408030) (lf 1099008059235991656) (lf 1679437)) (node (lf 9445732885817342951584) (lf 9371927873127721943092) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375377) (lf 141301337702468) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 141303082745924) (lf 155653)) (node (lf 15503581353) (lf 9297870661063897497616) (lf 9002902902068126203924) (lf 15503581353)) (node (lf 44535388872717) (lf 7822176178857304195102) (lf 1126034055449444456) (lf 44535388872717)) (node (lf 1925315) (lf 918836590779400246) (lf 1925315) (lf 1925315))) (node (node (lf 24740957921293) (lf 3211591) (lf 630578719186059272) (lf 24740957921293)) (node (lf 11879653521) (lf 7822122132363240767512) (lf 3355738138) (lf 11879653521)) (node (lf 8855378520966094717072) (lf 7822203205952626606120) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735783) (lf 1144050657277231224) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1204243) (lf 3187075) (lf 76969169600524) (lf 1204243)) (node (lf 8389107765) (lf 954865385785163800) (lf 945866977925742628) (lf 8389107765)) (node (lf 135804116066455) (lf 7896017206044386557996) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775538391) (lf 74775448027144) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 13745439023113) (lf 981891932693938220) (lf 1098956382188896270) (lf 13745439023113)) (node (lf 1728707) (lf 7527046286976412385308) (lf 1071965570347876420) (lf 1728707)) (node (lf 6241820701) (lf 9298113871936450363438) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245757) (lf 4563673114) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483200005) (lf 3293467) (lf 1071965570347876385) (lf 2483200005)) (node (lf 163830319906826) (lf 9297933711458680799248) (lf 9224434967738883866644) (lf 163830319906826)) (node (lf 44535523139599) (lf 6715425577628246376478) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577781959) (lf 7822347328837284118582) (lf 16577781959) (lf 16577781959))) (node (node (lf 918820095555379338) (lf 3359055) (lf 675614715459846152) (lf 918820095555379338)) (node (lf 93091568025198314593222676) (lf 8043492068447412797464) (lf 111055641018394) (lf 93091568025198314593222676)) (node (lf 51132995625029) (lf 9371765736944066543656) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372022478413690945710) (lf 9372081006510169096264) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 15944596496403) (lf 3441023) (lf 76970377756684) (lf 15944596496403)) (node (lf 4228309039) (lf 9371864807339775852568) (lf 135247849914404) (lf 4228309039)) (node (lf 5973286937) (lf 1080966176693944364) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393833) (lf 1062926485121409036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286173) (lf 1135017070347386952) (lf 1062927584633618446) (lf 1286173)) (node (lf 1468220762355195910) (lf 9297969746852769595420) (lf 129749620686916) (lf 1468220762355195910)) (node (lf 6376087631) (lf 7822239241346715402292) (lf 6376087631) (lf 6376087631)) (node (lf 140204578889967) (lf 141303619682330) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 40134926016521) (lf 3195179) (lf 1157562556744679498) (lf 40134926016521)) (node (lf 1062952877965025420) (lf 918836588229263376) (lf 1125982378402283542) (lf 1062952877965025420)) (node (lf 131406606491851) (lf 981886983952089118) (lf 131406606491851) (lf 131406606491851)) (node (lf 1126030764565946570) (lf 927853685907243084) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 96217938927759) (lf 3539287) (lf 74773770420232) (lf 96217938927759)) (node (lf 12819292311) (lf 6715389545532692463640) (lf 1098993765584617498) (lf 12819292311)) (node (lf 9003002018649834406036) (lf 7896125290236420390952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846348531) (lf 7896161339924160348238) (lf 16846348531) (lf 16846348531))) (node (node (lf 954848893111279762) (lf 878296495538143256) (lf 1107962482066489356) (lf 954848893111279762)) (node (lf 516157) (lf 9371927857734559154200) (lf 129749620391986) (lf 516157)) (node (lf 67626206978075) (lf 8043735273822407524396) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827377979483) (lf 1157554856136638478) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 990895282853224588) (lf 5756068777307456864272) (lf 1062930883167862804) (lf 990895282853224588)) (node (lf 44535120437257) (lf 1144016570403504156) (lf 909835983359918150) (lf 44535120437257)) (node (lf 17114587343) (lf 7822320306140008218676) (lf 17114587343) (lf 17114587343)) (node (lf 1056881) (lf 129749620129825) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1812045835) (lf 3326259) (lf 137449758998632) (lf 1812045835)) (node (lf 3288719405) (lf 8043735258429244735504) (lf 1125982378402545686) (lf 3288719405)) (node (lf 5436465169) (lf 9371900839435329765406) (lf 5436465169) (lf 5436465169)) (node (lf 139104127393965) (lf 1117009268303659092) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361882121) (lf 3441009) (lf 1107960283043528712) (lf 44531361882121)) (node (lf 16711622839) (lf 837768496938385432) (lf 111055641018404) (lf 16711622839)) (node (lf 103366625961301253300994070) (lf 9371909852132142661672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641074869) (lf 9371927890719907987540) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84023517546408279781031942) (lf 878297595452440606) (lf 9224434963340837355532) (lf 84023517546408279781031942)) (node (lf 1564849) (lf 9297870667660967264284) (lf 115455700910130) (lf 1564849)) (node (lf 138003676356819) (lf 927843789497286702) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372081034555501134010) (lf 141297310711830) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1318945) (lf 6420169578360718196752) (lf 81370840186900) (lf 1318945)) (node (lf 1486237360290619402) (lf 8043735265026314502172) (lf 1098989367538286666) (lf 1486237360290619402)) (node (lf 2105567) (lf 9371873829932193398836) (lf 2105567) (lf 2105567)) (node (lf 3449251) (lf 17247830066) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1161938600137375748) (lf 3277079) (lf 141303619682372) (lf 1161938600137375748)) (node (lf 15436464296) (lf 7600815242275805528080) (lf 8781559987581718446100) (lf 15436464296)) (node (lf 100344827939109294114897932) (lf 837764099294461982) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958569) (lf 981886985562701878) (lf 958569) (lf 958569))) (node (node (lf 42334217805837) (lf 3342663) (lf 9224002615577585745928) (lf 42334217805837)) (node (lf 1378131176279400466) (lf 9371648634557661675544) (lf 115454224138266) (lf 1378131176279400466)) (node (lf 1522266157712302098) (lf 7379508369780556333096) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 140203907735727) (lf 8855365006862502707272) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5570207763) (lf 3309947) (lf 1062926485121351692) (lf 5570207763)) (node (lf 12685107381) (lf 1116994972370796568) (lf 1098989367538040868) (lf 12685107381)) (node (lf 9076770979996205891734) (lf 9371756731943835041836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204444672183) (lf 141296371826696) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84122774184073) (lf 918841538447507508) (lf 78072305303566) (lf 84122774184073)) (node (lf 5704851525) (lf 9371720694350722990108) (lf 945866977925742660) (lf 5704851525)) (node (lf 14832853205) (lf 8855419035764380090414) (lf 14832853205) (lf 14832853205)) (node (lf 139104664527037) (lf 111055640731674) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 945866983227408458) (lf 1543577607)) (node (lf 3288703013) (lf 7600842263873569800208) (lf 82470351618070) (lf 3288703013)) (node (lf 61028197556239) (lf 7896017198347805163550) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584161833) (lf 9371900852629469298742) (lf 7584161833) (lf 7584161833))) (node (node (lf 1171471) (lf 3195219) (lf 74771354386440) (lf 1171471)) (node (lf 134152768102548) (lf 9371657641756916432920) (lf 130849266237466) (lf 134152768102548)) (node (lf 64327135043605) (lf 981886984623177768) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991730552880) (lf 8043735291414593568844) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46732801187861) (lf 878285499884830736) (lf 76972793675788) (lf 46732801187861)) (node (lf 8523341871) (lf 9298086838244058185752) (lf 1108015258624950308) (lf 8523341871)) (node (lf 16711885015) (lf 7822320301741961707564) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 1125988426924900364) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537051025421) (lf 981896882039767116) (lf 675621310382129172) (lf 33537051025421)) (node (lf 8486466157489772093634) (lf 7527091322972686172188) (lf 137447141605444) (lf 8486466157489772093634)) (node (lf 8523604055) (lf 900822192135667764) (lf 8523604055) (lf 8523604055)) (node (lf 140204578824383) (lf 4563697697) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 79791760605869319544422404) (lf 3326251) (lf 1157554860700041298) (lf 79791760605869319544422404)) (node (lf 3288719375) (lf 1116994971833925648) (lf 82470351814678) (lf 3288719375)) (node (lf 122609439662223) (lf 1144016570537721886) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584194605) (lf 1080976073238118476) (lf 7584194605) (lf 7584194605))) (node (node (lf 113810124955787) (lf 3375457) (lf 1125974681821003784) (lf 113810124955787)) (node (lf 1515577) (lf 7822194189957278826520) (lf 1126030756914511898) (lf 1515577)) (node (lf 1761367) (lf 7896134297435675148328) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 9298113889528636407886) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 927848735823216664) (lf 8781541968785162420236) (lf 1237015)) (node (lf 1056831) (lf 6346391615862070296604) (lf 137447141310514) (lf 1056831)) (node (lf 52232909840411) (lf 8043744281021662281772) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204713140467) (lf 141297176576020) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 34636696870935) (lf 6420151563962208682000) (lf 81368424153108) (lf 34636696870935)) (node (lf 99135754527527676485861384) (lf 8855337961075482624028) (lf 945864780378947654) (lf 99135754527527676485861384)) (node (lf 778321) (lf 9298059832039456702516) (lf 778321) (lf 778321)) (node (lf 2105585) (lf 141303619682340) (lf 2105585) (lf 2105585)))) (node (node (node (lf 122891) (lf 3424567) (lf 1126029657402867745) (lf 122891)) (node (lf 3288702993) (lf 9298239956233342550032) (lf 909809595080851478) (lf 3288702993)) (node (lf 5436416017) (lf 6641602578033813061672) (lf 5436416017) (lf 5436416017)) (node (lf 1135037413930401964) (lf 1080981570796257366) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 8707502790911056789516) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 7896017195049270280216) (lf 130849266237476) (lf 12416524441)) (node (lf 135804250415315) (lf 837765199745630252) (lf 135804250415315) (lf 135804250415315)) (node (lf 1117027414004367540) (lf 9298140915524447191126) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 100615985504407) (lf 918841536971112478) (lf 675618011847245838) (lf 100615985504407)) (node (lf 1548465) (lf 837761900136955932) (lf 1126015363751493682) (lf 1548465)) (node (lf 999920078253867210) (lf 1144016571611463726) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9372076526007534436538) (lf 82467935756310) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270353) (lf 7600761199080276983824) (lf 1107966880112853012) (lf 270353)) (node (lf 129206375243915) (lf 8855401011470265925660) (lf 9224434997425697816650) (lf 129206375243915)) (node (lf 2105565) (lf 9298113875234985246772) (lf 2105565) (lf 2105565)) (node (lf 3383707) (lf 141303753916466) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13020315786) (lf 3424537) (lf 141304022384708) (lf 13020315786)) (node (lf 57727649128485) (lf 9371702673355143708688) (lf 8781596016378737475604) (lf 57727649128485)) (node (lf 121509793849485) (lf 7822194193255813709854) (lf 121509793849485) (lf 121509793849485)) (node (lf 892997) (lf 7822320307239519846454) (lf 892997) (lf 892997))) (node (node (lf 95118293049483) (lf 3195211) (lf 666607514997129224) (lf 95118293049483)) (node (lf 29140480991253) (lf 6641539518842936737816) (lf 134148203511834) (lf 29140480991253)) (node (lf 120410819158163) (lf 7896017203845363302440) (lf 120410819158163) (lf 120410819158163)) (node (lf 140203773452495) (lf 9298113886230101524552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422773267) (lf 3416479) (lf 891789696731217932) (lf 3422773267)) (node (lf 12685058221) (lf 7822320290746845429784) (lf 1062964968028782628) (lf 12685058221)) (node (lf 5973401685) (lf 7896026213243641315372) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323415) (lf 725160913262510092) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7969822190145161576596) (lf 109964250529864) (lf 1062927584633323534) (lf 7969822190145161576596)) (node (lf 5167947781) (lf 9371729701549977747484) (lf 1107996566926999620) (lf 5167947781)) (node (lf 14832804045) (lf 9298239972726016966702) (lf 14832804045) (lf 14832804045)) (node (lf 9445872510601273245884) (lf 141301337702426) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 141300801011786) (lf 4764917767)) (node (lf 7315234829) (lf 7379508356586416799760) (lf 891795194289356822) (lf 7315234829)) (node (lf 100948774286038799349235726) (lf 7379517371482252951582) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129453998121) (lf 9372062982216054931510) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789794823) (lf 3342675) (lf 74773770305544) (lf 43432789794823)) (node (lf 31339772796951) (lf 6715371531134182948888) (lf 909835981346619418) (lf 31339772796951)) (node (lf 102762974726248130400518164) (lf 7600959370658021179432) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507191877809) (lf 9298122895628379537484) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235091) (lf 878296495001272336) (lf 1125976880844259340) (lf 117108257235091)) (node (lf 12819325087) (lf 8855392002071987912728) (lf 1126030756914511908) (lf 12819325087)) (node (lf 14564368537) (lf 7600977387255553949740) (lf 14564368537) (lf 14564368537)) (node (lf 136905775325369) (lf 78069889245198) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663781805736230924) (lf 981901280086278228) (lf 7453160227091591118868) (lf 85837127663781805736230924)) (node (lf 1035945575865442498) (lf 918836589034569756) (lf 1126029657402867780) (lf 1035945575865442498)) (node (lf 8523603999) (lf 963872586918969396) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106302) (lf 108856349065249) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 110512261243017) (lf 3359023) (lf 1157560358258262098) (lf 110512261243017)) (node (lf 11142328850567662002190) (lf 7896107262643771342864) (lf 891795194289618966) (lf 11142328850567662002190)) (node (lf 8781587041621250719886) (lf 7896107270340352737310) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389500973) (lf 981897980947415118) (lf 8389500973) (lf 8389500973))) (node (node (lf 927828394321764490) (lf 3490145) (lf 74773770567688) (lf 927828394321764490)) (node (lf 3825639465) (lf 9371720692151699734552) (lf 115454224252964) (lf 3825639465)) (node (lf 52232641470487) (lf 9371873823335123632168) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389566517) (lf 9298140911126400680014) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447000599) (lf 1144021517937393688) (lf 9076707888363561631756) (lf 47832447000599)) (node (lf 466993) (lf 7379409283991684235292) (lf 1107994367903711282) (lf 466993)) (node (lf 67626072694811) (lf 9371927868729675431980) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067163867) (lf 909815645347594260) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 52231030431771) (lf 7526956208386795044880) (lf 1062930883167944724) (lf 52231030431771)) (node (lf 972891882211819656) (lf 7896125283639350624284) (lf 1062958370959196230) (lf 972891882211819656)) (node (lf 761889) (lf 8043699249423435006004) (lf 761889) (lf 761889)) (node (lf 3227907) (lf 137449758998564) (lf 3227907) (lf 3227907)))) (node (node (node (lf 614411) (lf 3408193) (lf 1126030756914511905) (lf 614411)) (node (lf 7583703057) (lf 6346382606463792283672) (lf 9076707893861119770646) (lf 7583703057)) (node (lf 16174948559) (lf 7600833269868454576168) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574767) (lf 1080983769819512922) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316511015049) (lf 3342711) (lf 8707529812508821061644) (lf 97316511015049)) (node (lf 137451705696443) (lf 837769596450029592) (lf 909835981346619428) (lf 137451705696443)) (node (lf 122609976631495) (lf 8855220876281263800364) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827109511255) (lf 9372081016405773746266) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782145171) (lf 1135014319085289502) (lf 78069889187854) (lf 118209782145171)) (node (lf 1515681) (lf 7822176177757792567324) (lf 137447141605426) (lf 1515681)) (node (lf 1126021967331868874) (lf 9371846805035894243374) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732019261) (lf 1157540563022135318) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319057) (lf 9371648630159615164432) (lf 945837291111743508) (lf 1319057)) (node (lf 8634004080183119200394) (lf 9298239962830412316700) (lf 9076870056433054236754) (lf 8634004080183119200394)) (node (lf 1777825) (lf 9371909858729212428340) (lf 1777825) (lf 1777825)) (node (lf 3244303) (lf 141300800766020) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 4630585349) (lf 3162395) (lf 141300532576326) (lf 4630585349)) (node (lf 11879653513) (lf 7379472327789397770256) (lf 1098959680724336660) (lf 11879653513)) (node (lf 990906280989769868) (lf 7379481342685233922078) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 565285) (lf 7822338321638029361206) (lf 565285) (lf 565285))) (node (node (lf 112710479126669) (lf 3342667) (lf 7748299118475156291592) (lf 112710479126669)) (node (lf 64325255864357) (lf 7526983234382605828120) (lf 6979731482) (lf 64325255864357)) (node (lf 8929188018558074372242) (lf 7379517376979811090472) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 9371927884122838220872) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161191059) (lf 3539325) (lf 1071933684510392332) (lf 14161191059)) (node (lf 16980091053) (lf 9298059816646293913624) (lf 1126015363751493668) (lf 16980091053)) (node (lf 5973385289) (lf 927843789363068972) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968363702) (lf 76968230133772) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10404098780955983101962) (lf 131954483085424) (lf 891790798524825614) (lf 10404098780955983101962)) (node (lf 47834058006599) (lf 7527082315773431414812) (lf 1071972167417741380) (lf 47834058006599)) (node (lf 14832738461) (lf 837769598329077812) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634747966) (lf 129753177489434) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 22541129293829) (lf 3424553) (lf 1157555959674814538) (lf 22541129293829)) (node (lf 130304812884109) (lf 7896017190651223769104) (lf 1062931982679572502) (lf 130304812884109)) (node (lf 114912858267791) (lf 918836589168787486) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 981894682412531784) (lf 15906726091) (lf 15906726091))) (node (node (lf 81605370723245044522893318) (lf 3539285) (lf 74771354501128) (lf 81605370723245044522893318)) (node (lf 65425170161687) (lf 7822176175558769311768) (lf 111057654333466) (lf 65425170161687)) (node (lf 121510330785941) (lf 9298059825442386935848) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011597390000) (lf 9371927886321861476428) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117108525703317) (lf 963877532305375248) (lf 76972793823244) (lf 117108525703317)) (node (lf 17114325175) (lf 8855401009271242670104) (lf 108856349327410) (lf 17114325175)) (node (lf 1794139) (lf 9371864818334892130348) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 1157533965415399438) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121508719730829) (lf 1144031966183538774) (lf 81366276587540) (lf 121508719730829)) (node (lf 40136939708425) (lf 981886983817871388) (lf 1108019656671526980) (lf 40136939708425)) (node (lf 14967070879) (lf 1135009372759359540) (lf 14967070879) (lf 14967070879)) (node (lf 2105473) (lf 141301337702436) (lf 2105473) (lf 2105473)))) (node (node (node (lf 109962438312073) (lf 3195187) (lf 130849266532385) (lf 109962438312073)) (node (lf 16040583343) (lf 9371864802941729341456) (lf 1062931982679834646) (lf 16040583343)) (node (lf 1712209) (lf 9298059819944828796958) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 1144027567533047886) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 3244399) (lf 8707773004689676255240) (lf 1187857)) (node (lf 8120639513) (lf 7527055291976643887128) (lf 134148203626532) (lf 8120639513)) (node (lf 52232641372183) (lf 9371900844932887904296) (lf 52232641372183) (lf 52232641372183)) (node (lf 139104664576213) (lf 8855401042256591503444) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832446984199) (lf 918841536836894748) (lf 9076743917160580661260) (lf 47832446984199)) (node (lf 1056817) (lf 7895918118056491204636) (lf 1062960569982206002) (lf 1056817)) (node (lf 121510733439179) (lf 7896017207143898185774) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578791643) (lf 1062930883167920148) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 999887088878010510) (lf 9297843639466133225488) (lf 1125981278890655764) (lf 999887088878010510)) (node (lf 50033081294923) (lf 8043708243428550230044) (lf 945866979402203210) (lf 50033081294923)) (node (lf 106390194915959185433296928) (lf 7896134304032744914996) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3318163) (lf 111055640870945) (lf 3318163) (lf 3318163)))) (node (node (node (lf 111060205011083) (lf 3522881) (lf 1157560360539963508) (lf 111060205011083)) (node (lf 16174686383) (lf 837755302798655512) (lf 1062931982680129558) (lf 16174686383)) (node (lf 14027432081) (lf 6715398561528040243240) (lf 14027432081) (lf 14027432081)) (node (lf 1648379043718479918) (lf 1117024661466447984) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 6493974569610265067656) (lf 3449251) (lf 7453160222693544607756) (lf 6493974569610265067656)) (node (lf 16778772667) (lf 8043600154838469885976) (lf 1071965570347876388) (lf 16778772667)) (node (lf 118211661586583) (lf 837768498280562732) (lf 118211661586583) (lf 118211661586583)) (node (lf 1684415537923153974) (lf 10805583908) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 963870386017198226) (lf 981891932425502760) (lf 945833992576598030) (lf 963870386017198226)) (node (lf 2105505) (lf 6641602571436743295004) (lf 909835981346619460) (lf 2105505)) (node (lf 8389369947) (lf 9298086850338686091310) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672121417788) (lf 1071945232067444758) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3557138469) (lf 837756401773428752) (lf 1098959680724041748) (lf 3557138469)) (node (lf 44535388921925) (lf 6715371534432717832222) (lf 1108015258624950376) (lf 44535388921925)) (node (lf 1925351) (lf 9150666023434607001652) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 10805379140) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 141303216980036) (lf 90119)) (node (lf 15503646889) (lf 6641584550441164013584) (lf 7748542319452104507412) (lf 15503646889)) (node (lf 59928551661581) (lf 7895963155152276619294) (lf 9224444023316650246252) (lf 59928551661581)) (node (lf 1990851) (lf 927843790034157622) (lf 1990851) (lf 1990851))) (node (node (lf 42333143965709) (lf 3227975) (lf 7305541231908302716936) (lf 42333143965709)) (node (lf 16174686377) (lf 7895909108658213191704) (lf 4563697690) (lf 16174686377)) (node (lf 1728595) (lf 7895990182247599030312) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 1144052856300486780) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675923) (lf 3219847) (lf 76970377560076) (lf 1543675923)) (node (lf 4094009373) (lf 963872585039921176) (lf 111057654333476) (lf 4094009373)) (node (lf 9076798002144061571270) (lf 8043591158634331406380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775538359) (lf 74775448289288) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 84628054252200188107210772) (lf 981891932828155950) (lf 1107963581577854990) (lf 84628054252200188107210772)) (node (lf 46734412161093) (lf 7822194192156302082076) (lf 1098987168514752580) (lf 46734412161093)) (node (lf 8389369933) (lf 9371900848231422787630) (lf 8389369933) (lf 8389369933)) (node (lf 139105067180221) (lf 10805084186) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4630683653) (lf 3326235) (lf 1157555959406379078) (lf 4630683653)) (node (lf 19998801930) (lf 9371720687753653223440) (lf 9224443974938138624020) (lf 19998801930)) (node (lf 61028197556295) (lf 837768497341038622) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023655) (lf 9298086854736732602422) (lf 2023655) (lf 2023655))) (node (node (lf 918828891648401546) (lf 3440975) (lf 74769206820872) (lf 918828891648401546)) (node (lf 134702859460757) (lf 8855148807692109463576) (lf 115454224400410) (lf 134702859460757)) (node (lf 64327135158341) (lf 900822191330361384) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856946281) (lf 8855365009061525962828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004497941) (lf 3473791) (lf 891789696731332620) (lf 29139004497941)) (node (lf 4228309023) (lf 7822347312344609701912) (lf 137447141605412) (lf 4228309023)) (node (lf 8120901657) (lf 1135009372222488620) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077785) (lf 1157554856002420748) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 15944730714125) (lf 1144024269602144328) (lf 1098956382189453326) (lf 15944730714125)) (node (lf 1468220762757849094) (lf 9371756723147742019612) (lf 130849266532420) (lf 1468220762757849094)) (node (lf 8523604059) (lf 7896026217641687826484) (lf 8523604059) (lf 8523604059)) (node (lf 140204578889951) (lf 141303753916442) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 40134926082057) (lf 3244331) (lf 115455700910113) (lf 40134926082057)) (node (lf 129754989961356) (lf 927843787484020752) (lf 82467935895574) (lf 129754989961356)) (node (lf 122609439694991) (lf 1080966175754420254) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941613) (lf 954875283671515212) (lf 1941613) (lf 1941613))) (node (node (lf 113810124972175) (lf 3359067) (lf 1062924286098292744) (lf 113810124972175)) (node (lf 16577454263) (lf 837764098891808792) (lf 129749620686874) (lf 16577454263)) (node (lf 1098997070630109332) (lf 8043699242826365239336) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577880275) (lf 8043735292514105196622) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087250813074) (lf 107214867202072) (lf 1125976880844406796) (lf 954862087250813074)) (node (lf 516153) (lf 9298239960631389061144) (lf 130849266237490) (lf 516153)) (node (lf 52232909905995) (lf 9150539918246993887276) (lf 52232909905995) (lf 52232909905995)) (node (lf 207816154382459) (lf 1157555955648282638) (lf 207816154382459) (lf 207816154382459))) (node (node (lf 8117414157133615890572) (lf 5829855753602429288464) (lf 1098959680723697684) (lf 8117414157133615890572)) (node (lf 57729259970569) (lf 7600959364060951412764) (lf 8707773038774536716358) (lf 57729259970569)) (node (lf 14966972575) (lf 7896107282434980642868) (lf 14966972575) (lf 14966972575)) (node (lf 2105599) (lf 141303082745892) (lf 2105599) (lf 2105599)))) (node (node (node (lf 106507) (lf 3391797) (lf 141304022384744) (lf 106507)) (node (lf 3288719401) (lf 8855391997673941401616) (lf 9002902903167637831702) (lf 3288719401)) (node (lf 5436448841) (lf 8043744273325080887326) (lf 5436448841) (lf 5436448841)) (node (lf 1135039063399416012) (lf 1135023666813173844) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44533509398537) (lf 3457393) (lf 639588115316588556) (lf 44533509398537)) (node (lf 12416622761) (lf 7379508360984463310872) (lf 115454224400420) (lf 12416622761)) (node (lf 103367511432038939215151126) (lf 9371927866530652176424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 9298239993616737894484) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 87421443301523) (lf 878300893987373086) (lf 9224443970540092112908) (lf 87421443301523)) (node (lf 1564833) (lf 9371657643955939688476) (lf 1062964968028782642) (lf 1564833)) (node (lf 138003676356811) (lf 981886985025830958) (lf 138003676356811) (lf 138003676356811)) (node (lf 9372081034555501002938) (lf 82465788272662) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 270367) (lf 6641530507245635469328) (lf 1062930883168059412) (lf 270367)) (node (lf 120410416455883) (lf 8855392004271011168284) (lf 1107996566927245386) (lf 120410416455883)) (node (lf 1826977) (lf 7896161325630509187124) (lf 1826977) (lf 1826977)) (node (lf 3482023) (lf 141303082745906) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204363) (lf 3326231) (lf 135247849619489) (lf 1204363)) (node (lf 15436529832) (lf 7822176171160722800656) (lf 9076707892761608142868) (lf 15436529832)) (node (lf 130306155323595) (lf 7379472335485979164702) (lf 130306155323595) (lf 130306155323595)) (node (lf 860229) (lf 1080966177365033014) (lf 860229) (lf 860229))) (node (node (lf 86321394720907) (lf 3424585) (lf 639585916293333000) (lf 86321394720907)) (node (lf 168228769128466) (lf 6198817661073102192664) (lf 6979616794) (lf 168228769128466)) (node (lf 1522266157846519826) (lf 7527082322370501181480) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 132507191861423) (lf 9371873840927309676616) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1812127763) (lf 3342715) (lf 1098955282677186572) (lf 1812127763)) (node (lf 12685107373) (lf 1135009370880311320) (lf 1107996566926999588) (lf 12685107373)) (node (lf 9076798002144061472918) (lf 837769597792206892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775308983) (lf 1157554855733985288) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119307280507029) (lf 954870335466537012) (lf 909805195021025294) (lf 119307280507029)) (node (lf 46734143692805) (lf 837765198671888412) (lf 111057654333508) (lf 46734143692805)) (node (lf 14832853197) (lf 9150566940944269787182) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131196) (lf 141300800765978) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 945866981079924810) (lf 4764803079)) (node (lf 4094009381) (lf 8855220860888101011472) (lf 1098960780235325462) (lf 4094009381)) (node (lf 52232104501263) (lf 8043591150937750011934) (lf 52232104501263) (lf 52232104501263)) (node (lf 8121032777) (lf 9298122883533751631926) (lf 8121032777) (lf 8121032777))) (node (node (lf 25840603766799) (lf 3227987) (lf 891787497707962376) (lf 25840603766799)) (node (lf 134153036538004) (lf 6346436649659320827928) (lf 134148203773978) (lf 134153036538004)) (node (lf 102762974726248130400632900) (lf 1080966176425508904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279994892218925104) (lf 9298113888429124780108) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 83418980732527781374738436) (lf 878287698908119056) (lf 1062926485121548300) (lf 83418980732527781374738436)) (node (lf 8523341855) (lf 9371873814539030609944) (lf 1126029657402867748) (lf 8523341855)) (node (lf 14564384921) (lf 7896107278036934131756) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 1157562552583929868) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 51129237069837) (lf 1135019269370642508) (lf 675621311321653268) (lf 51129237069837)) (node (lf 963883583378350274) (lf 7822239228152575868956) (lf 1071986461069115460) (lf 963883583378350274)) (node (lf 6376054815) (lf 918836590645182516) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388959) (lf 10805084196) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 92919001391241) (lf 3391789) (lf 1157555960211685458) (lf 92919001391241)) (node (lf 4228243471) (lf 1144016569598197776) (lf 1062931982679687190) (lf 4228243471)) (node (lf 131405532684431) (lf 7527172388865490616350) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930637) (lf 1135019268766662732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697611) (lf 3408225) (lf 891787497708224520) (lf 113811198697611)) (node (lf 3825655861) (lf 7895981166252251250712) (lf 4563812388) (lf 3825655861)) (node (lf 48934106587159) (lf 8043708250025619996712) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727597867093) (lf 9371900865823608832078) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 17044108140551) (lf 954870333587488792) (lf 9224263826554996965388) (lf 17044108140551)) (node (lf 499769) (lf 6420178592157042720796) (lf 909835981346619442) (lf 499769)) (node (lf 67626341195803) (lf 9298122878036193493036) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204713140459) (lf 81368424128532) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 52228882915351) (lf 6641512492847125954576) (lf 909808493555646484) (lf 52228882915351)) (node (lf 114912455614601) (lf 9298059818845317169180) (lf 9002956972751445442630) (lf 114912455614601)) (node (lf 778273) (lf 9371846808334429126708) (lf 778273) (lf 778273)) (node (lf 3162371) (lf 135247849357345) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5033287691) (lf 3522871) (lf 1126029660020228204) (lf 5033287691)) (node (lf 7583703085) (lf 9372080975723843518480) (lf 8707773012386257649686) (lf 7583703085)) (node (lf 7583965201) (lf 6715389554328785485864) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063399170220) (lf 1117010367815286870) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849055752) (lf 3211639) (lf 666609713080860684) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 8043591147639215128600) (lf 134148203773988) (lf 16711622825)) (node (lf 119311441748119) (lf 7379481350381815316524) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513849524) (lf 9298239994716249522262) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171548823) (lf 954870333990141982) (lf 675618013994729486) (lf 118208171548823)) (node (lf 1548449) (lf 7379454319987958022172) (lf 129749620686898) (lf 1548449)) (node (lf 1126021967399051474) (lf 7600959373956556062766) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 68727732084845) (lf 891795194289332246) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319071) (lf 7822122127965194256400) (lf 1125981278890770452) (lf 1319071)) (node (lf 120410416439435) (lf 9298122869240100470812) (lf 9224480033421971603530) (lf 120410416439435)) (node (lf 1810593) (lf 9371900851529957670964) (lf 1810593) (lf 1810593)) (node (lf 3178761) (lf 108856349327393) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 872488965) (lf 3473689) (lf 909835981346619425) (lf 872488965)) (node (lf 10920724719606218129416) (lf 6420241635954756255760) (lf 9002956945263654748180) (lf 10920724719606218129416)) (node (lf 130305886871693) (lf 9297933719155262193694) (lf 130305886871693) (lf 130305886871693)) (node (lf 892965) (lf 8043681236124437119030) (lf 892965) (lf 892965))) (node (node (lf 112710479093899) (lf 3244363) (lf 666607516205088776) (lf 112710479093899)) (node (lf 64324987412517) (lf 6715326495137909162008) (lf 135247849357338) (lf 64324987412517)) (node (lf 133605361344659) (lf 8043591156435308150824) (lf 133605361344659) (lf 133605361344659)) (node (lf 140203773452463) (lf 9371900862525073948744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570256915) (lf 3441021) (lf 909804095509135372) (lf 5570256915)) (node (lf 12685058205) (lf 7896107267041817853976) (lf 1071972167417741348) (lf 12685058205)) (node (lf 5973401673) (lf 8043600165833586163756) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 675616912134291468) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7969822190145161576584) (lf 112163273785420) (lf 1098956382189158414) (lf 7969822190145161576584)) (node (lf 5704818693) (lf 6715425576528734748700) (lf 1126010965704917060) (lf 5704818693)) (node (lf 16980353237) (lf 9298276001523035996206) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 10805379098) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3522847) (lf 1062960569982205985) (lf 1122313)) (node (lf 59926403915789) (lf 7527082309176361648144) (lf 909809593067274262) (lf 59926403915789)) (node (lf 100949364644900102929432590) (lf 7822239229252087496734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66527500509225) (lf 9372080996614564446262) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863667727) (lf 3391829) (lf 1071931485487136776) (lf 43433863667727)) (node (lf 34638307680279) (lf 7379454317788934766616) (lf 945864778902454298) (lf 34638307680279)) (node (lf 134704738771155) (lf 7822320299542938452008) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153054011731837136) (lf 9371909871923351961676) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117108525670547) (lf 878300893047848976) (lf 891789696731480076) (lf 117108525670547)) (node (lf 17114325179) (lf 9298113859841822457880) (lf 1108019656671526948) (lf 17114325179)) (node (lf 16711885001) (lf 7822338316140471222316) (lf 16711885001) (lf 16711885001)) (node (lf 136905641107641) (lf 88520216051726) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 103914386137229) (lf 1135023667417153620) (lf 7748308132271480815636) (lf 103914386137229)) (node (lf 1646665) (lf 927843788289327132) (lf 1099009158747635780) (lf 1646665)) (node (lf 14967070935) (lf 981886985428484148) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099733975230) (lf 141300532297764) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92369178460297) (lf 3457327) (lf 1157562557281550418) (lf 92369178460297)) (node (lf 11879702671) (lf 8855337954478412857360) (lf 909809593067536406) (lf 11879702671)) (node (lf 8781650092566125297806) (lf 8043681222930297585694) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315497005) (lf 1080977172749746254) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837190414786698) (lf 3514795) (lf 1107960283043233800) (lf 927837190414786698)) (node (lf 3825639449) (lf 6641611576436974796824) (lf 6979731492) (lf 3825639449)) (node (lf 65426781003847) (lf 7896161319033439420456) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329169461) (lf 9298239990318203011150) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327047) (lf 878288799225069596) (lf 9224281840953506480140) (lf 30238650327047)) (node (lf 466977) (lf 7526983236581629083676) (lf 1126008766681628722) (lf 466977)) (node (lf 67626072629275) (lf 9372026947921477763116) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067032763) (lf 909808497246945300) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664234464075638292494) (lf 7600743184681767469072) (lf 1071938082556903444) (lf 86441664234464075638292494)) (node (lf 972891882211819656) (lf 8043699236229295472668) (lf 1098987168515031110) (lf 972891882211819656)) (node (lf 729169) (lf 9298077846437966217268) (lf 729169) (lf 729169)) (node (lf 3260675) (lf 141304022384676) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597722763) (lf 3440961) (lf 1126030759531855982) (lf 9597722763)) (node (lf 11879702701) (lf 6420169582758764707864) (lf 9224281846451064619030) (lf 11879702701)) (node (lf 14027448465) (lf 7822194198753371848744) (lf 14027448465) (lf 14027448465)) (node (lf 62129856700463) (lf 1117012566838542426) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697059465) (lf 3375481) (lf 9224038646573628030988) (lf 114908697059465)) (node (lf 137451705696443) (lf 7379517368183718068248) (lf 945864778902454308) (lf 137451705696443)) (node (lf 135804653068499) (lf 9297942734051098345516) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440148023) (lf 9298276037806919712880) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782210711) (lf 107214867333160) (lf 78068681310222) (lf 118209782210711)) (node (lf 2105529) (lf 7895963154052764991516) (lf 1099008059235991602) (lf 2105529)) (node (lf 1810525) (lf 7822338317239982850094) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 88520753217558) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29140078370853) (lf 6198817656675055681552) (lf 81370840334356) (lf 29140078370853)) (node (lf 8634058123378647646346) (lf 9372080982320913285148) (lf 9224444009022999085138) (lf 8634058123378647646346)) (node (lf 2105553) (lf 9150566944242804670516) (lf 2105553) (lf 2105553)) (node (lf 3260687) (lf 115454224400417) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1409392645) (lf 3195163) (lf 1062958370958917665) (lf 1409392645)) (node (lf 12416524425) (lf 7527046280379342618640) (lf 1107966880113295380) (lf 12416524425)) (node (lf 8707854109071898132620) (lf 7822203200455068467230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577847527) (lf 7896125297933001785398) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 3391821) (lf 666607518621007880) (lf 112711552868493)) (node (lf 64324987297813) (lf 7600770210677578252312) (lf 129749620244506) (lf 64324987297813)) (node (lf 8929206032956583854226) (lf 7527091329569755938856) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8855513644349823500462) (lf 9298239987019668127816) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 3359103) (lf 1098955282677268492) (lf 14161207443)) (node (lf 16980091037) (lf 9371846792941266337816) (lf 129749620686884) (lf 16980091037)) (node (lf 8120901717) (lf 954865387127341100) (lf 8120901717) (lf 8120901717)) (node (lf 9150697582724241866934) (lf 76970377617420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85232590831888008332066826) (lf 138551552852092) (lf 909805197034340366) (lf 85232590831888008332066826)) (node (lf 47833655336967) (lf 7822230220953321111580) (lf 1098993765584617540) (lf 47833655336967)) (node (lf 16980353181) (lf 7379517383576880857140) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186634616894) (lf 141303082745882) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133315338245) (lf 3457321) (lf 1098989367538040865) (lf 40133315338245)) (node (lf 103365905588364) (lf 8043591143241168617488) (lf 1071939182068531222) (lf 103365905588364)) (node (lf 122609439695047) (lf 927843788423544862) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846282987) (lf 1080973874214862920) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365067) (lf 3359063) (lf 891787497708077064) (lf 87420906365067)) (node (lf 11437512784544570728470) (lf 7895963151853741735960) (lf 1062960569982205978) (lf 11437512784544570728470)) (node (lf 134704470319253) (lf 9371846801737359360040) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 9372026965513663807564) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136316053) (lf 981891930814890000) (lf 1062926485121695756) (lf 117110136316053)) (node (lf 12819226783) (lf 9298122867041077215256) (lf 111055641018418) (lf 12819226783)) (node (lf 67626206978131) (lf 8855364991469339918380) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410315055288) (lf 1157536164438687758) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 846764701413179532) (lf 1144034165206794330) (lf 81367216111636) (lf 846764701413179532)) (node (lf 57729796874311) (lf 1080966175620202524) (lf 1126034055449444420) (lf 57729796874311)) (node (lf 14967038159) (lf 1144016572014116916) (lf 14967038159) (lf 14967038159)) (node (lf 1056895) (lf 6979616801) (lf 1056895) (lf 1056895)))) (node (node (node (lf 900812294652559497) (lf 3227955) (lf 130852689133672) (lf 900812294652559497)) (node (lf 16040452239) (lf 8043708236831480463376) (lf 1071939182068793366) (lf 16040452239)) (node (lf 5436465229) (lf 8855364983772758523934) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091597) (lf 963886880972783700) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9346855575561) (lf 3285391) (lf 945830695518486536) (lf 9346855575561)) (node (lf 12416639157) (lf 7895990173451506008088) (lf 135247849472036) (lf 12416639157)) (node (lf 65427317907479) (lf 8043744278822639026216) (lf 65427317907479) (lf 65427317907479)) (node (lf 134706483601589) (lf 9298122900026426048596) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84022336846697872777953286) (lf 954870333855924252) (lf 1125976880844701708) (lf 84022336846697872777953286)) (node (lf 96718788214909369626001440) (lf 8043492070646436053020) (lf 1071967769371164722) (lf 96718788214909369626001440)) (node (lf 138003542139091) (lf 8043591159733843034158) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578791611) (lf 1062938032678469652) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 999903581619609750) (lf 9371630615761105649680) (lf 81368424267796) (lf 999903581619609750)) (node (lf 12175256455500821782538) (lf 8855364982673246896156) (lf 9002956974950468698186) (lf 12175256455500821782538)) (node (lf 1827037) (lf 8043708256622689763380) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 141300800766002) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155085) (lf 3547567) (lf 5239505895649074839560) (lf 1155085)) (node (lf 11879686313) (lf 7379400274593406222360) (lf 1071939182069088278) (lf 11879686313)) (node (lf 16174948553) (lf 7379481348182792060968) (lf 16174948553) (lf 16174948553)) (node (lf 1648386740299874350) (lf 1135039059975962736) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 9002686724887965515788) (lf 7674638256168252850316)) (node (lf 1548349) (lf 9297978751853001097240) (lf 1098987168514752548) (lf 1548349)) (node (lf 135804116164759) (lf 7379508371979579588652) (lf 135804116164759) (lf 135804116164759)) (node (lf 1684412239320891446) (lf 141303082745889) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963870386419859607) (lf 107214867365932) (lf 78072305188878) (lf 963870386419859607)) (node (lf 9445588753034933305504) (lf 6715389547731715719196) (lf 945864778902454340) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 7896161322331974303790) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792886373586534460) (lf 1125988427595989014) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3020201989) (lf 7379409277394614468624) (lf 1107966880113000468) (lf 3020201989)) (node (lf 59928551710789) (lf 837761900271173662) (lf 1126029657402867816) (lf 59928551710789)) (node (lf 1990887) (lf 9298276004821570879540) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 8657895492) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p33250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17842f485f30a6a14e429d852f03ba300462a8c5318b62d543e1813b18521b4c16c84cf186a16042c18c4f18ba0c7c1bf81c5064602846078301298b0a941af8867122a21d261ac7c3096a22dc3f188cf11f2177426f872a899f09fc13c8c0f15260c0415288670fc621d4127835e832f072c0a6803b007a02b40cb8743099e0d8c1b594b505ee52ba267c1970396053401f803b007a038c0f680ad0032007400b801b006e30d42678a8f299a531487854d38a6e1cfaa62c037298a00dca6c94d3295953660d2801700360014001814302960474251911929af155424694d58346533e457882191e22082a66c0370076053461a81cb007e006c00b801d003207b4071803d032e133ca66803b06c21d0c17d8a98a99b00dc01d8c35034a533ca6694d3861a2a62a66c743299953467d98faf06fd533e01d803d151e037400c801d003647340a1800f014609fc7d98faf06fe0c3c54c54cd85f22a62a60c5e907b1133e0a681f32936530429c84cf06c21d0c17d8c3aa997182436084c0a99311fc35e54bb8c7619b20cbc01b002e00740cb9112a9630db411046df84fe0c5411f44cf834a0534a4d94b10a2614d429c853b0a5e303c62a8c5318b60c1c2c287c3036a20ac41687e30fca233c45c84cf0961065e0e5814d007e00ec01e80ad0032005c00d80370dbe52ec06e81a5001e028c0f680ad186a065c1b394c1298f2a3ca62c365044153060c8949b298204cc29c830318513f567ea8fd706fd53060f98191293604cc09a85390a7630a46298c5b05b2161436994bd836a0a94416886991fa21a2a5cc6c50c1152c60f994b9032130d605681ef2962076a36fc1cb029a00ec01e80ad297630d40d281cb029a00fc01d803d01c207b406e80ad0032007400b801b006e53041b394bd29622a6c36f836105522a5454c830306c20c8c17d83310ea62a5c55582cf290152f60d28191293617842f485f10a6a14e40ee814918a61614a6280ab0146303c03c830729795316a6186c125e553060d2814d296a530454d86df2396477436282cb23b60aec54b46df828a050c36f85312986529405554c3862a0aaaa60c1a503e60644a4d94b90bd217c429a85390156028c6078c5300f20c1c2c294bd883606d4323883104721fa44294c358396053401d803d015a30d4a5dc36306d652d417994ae986b006400e801b239a06940e5814d007e00ec01e80dd015a007400d8037297602ac051801100f252f41b08c35028a050c15584bf25ca4b9c2a994b115321f6419980b3152530d61b38361034a0534a4d85e10a6a077461a8148a97b0694a5a94bd028a2a6c2ca853108f24bcc20d83d50c7652fe3148608a97b52d40d2949b0a6a14e40a494ad061a30eaa5dc0ad29760d941b394bd2962088454754bda936178429c81dd04423002a5dd4b529722a3c13f8220a97307cca4d85f30a6a14e40a48c01062a09fc1bf4197a96a52b41878196a96f07cc0c854b583de076aa52c47907b130d61b2814d027e526c297849d0bc217a429c856d18aa30ec6298c5705f60cc424494a5186a4d0415d93a0a96718ec30454b186ce02b40ee8335067e17842e3949b160602cc56c54ad85e652b40ed81979532065c61d54af97fe0bb454c54ad83de07cc54c54ab8b7a15b2a54c59b0f29529e0d1949f044d5296313872104220d043d28260a9470cc417954a18c7e523a549cc1d032e2a4aa2ad4551011527e411949d91be2122a18c3e12862089a0cbc1f30a72065aa4dc1f3032d4dfe214937ea933225c4575497800a000c0d18749292b2094a49c8cb121952463d18886a91f1884304548d861652023d1c8f10fe913563df85ad0f45133e26a84cf0bb9522e30f8608a9131e9430f8720875b0e041d65487914223a441754858f7e16c43d154838f7e1e8aa40c7c10b160d7c0da887528ff2454415547d86be239c47488788fb3001400181a310461f6444c83e4a8f722bc484c8f1121122fe49088bea8f324844525477a86250ca406c8df101951d63e687c90f8e3b6433a8ed6a8e71554a2c488b9196222aa38c3e528df50c4114546d8212007ca29800d28d750dc41054538212514aa34c1c903451f863f0884ca0a7183482947dd90961f6e00687dd0fb5519e1f294312831225644a83a2a8cb043c0e581a3017a207c3f9c9070fe5518e27e8180a8c30eec808545f891e5176a2b83a6a8b7047c00a545989ae0e9ca079457910a515648388ac912f23c444b4fcd8c3a3f327d5cfd90c3a3eaa403c905100d514e0d381a09c6718ac71954518da21b3ca27c28f288a1232459c8cb1165513646f88b0a8971864808544985e61d92a23c48f0522511645988cb10c5510e6c98764892b125400a54419e4e1004802543f852e0a3aa11d42320d150f63e587c9097e1ba2a1dc8df10c150e60068897286f23c43ea543581e201dc06b543380ea0f8aa0ed42f07c933de3e687c9283a33daa18c84b285f232c44d542d87fe0f8aa15c07307c950a6213942787ca50961d38895a82a2252a11c615200d50863e587c709f61c6aa0fc0cd002950763e687c90ca619646ca4cf799ee193c67a4d9386d20dc41794d8d8f9a1f1c6c68d930ce60f92a0dc077002950660388228a82f212c1145415920e2212a09c8f1108d504627e84a0a81f045c2474f75823204441648f74a81b11ac13986350d59) (ReplayFast.packedGroup 6 0x3e2480a8ebf8aaa511a744c6030dd1355e0a085f70be60f646ab8e89122633ae3e487c719d6193c32994f51ab533ae3e687c90f8e3beca7a8778922717dc2f983d90f9a1f2c3e3891320b63be4750863719d53a261bd83770441355e1c087cd0f961f242fb85e506f60dc433794f90cce532431e85fd0c0608fc1d886e908ae04e4a0d49138bee17cc1ec87cb0f8e416c8028f0f078e3a8c3198cbe900b194c6ad47798f9a1f1c3bc47e3877a40723bcc64f0cb2355a158c7eb1009050615894f505621f1c3e58ec10f923b0c3e68ebf0bda0df41bd837706e234f4328905b0c6218cc7448cc9044200dc0298a5d1e1a2f6c0e287cd0f8e3afc52e846f05621f247618d3d0ca23bfc184826f0f7a01fc0a080ef0ffa53ec3f189130ef154063e587c90be617b437586f10d86130aa5ec1e9297953fe15284cf102553f63e487cd29ee19baa7cc7cd0f961f2437586030ccd0ac63e487cd0cce18eca7c41418f961f1c76087c91d860ddc1b886cd0da21b3c6ec8eb10562048c0a0813f17b62c940f4858b061606d429382dd031620ae41589151025239e3f388e6a9f71d0ca7cc7c706e20da417c8e50a9ef0dec1b8823ea9eb0dec1b882409e1b06941158651010a02ac7934f0b9e163c241dd8f0c90871fac42154f38cee41a2a78c61d043553be2ab9030a9db09d423786aea9d70c143bf54e98616162c397877f29cf23e4a72c915122538ce71994df9f86187480048819196220271ac8fd122d206e3f5881a9c671f1c3e58e350f9a38ca825d067206a154482554db8f9a1f242fb85ed06f60dc411f8fc7883a19ba351cf2704623f1a350c6a30bfa1a82a6cc06f07c1511e08c9446a9931f343e486390ccd531e24788b1801a22c446f87d6a963187c34d54af8c420ed2a56c229282622ba482d05b0fdf183c80247cf830a003402687cf120a1fba7e4cca5200d3d3627e83b4994b18747e44c7d8f8e17142fd4c518b26071261ac33503c130765c0830917850ed61c083b481c7038c0da4c0986d217940f04bf986d6528a556c5dd155a12d2552c5dd154a1e7a554c5dd29062a96a6e88cc90eb07c42c98874953b06e4a42491f923e24844884a9b8622070e0f881c2952f07c4188833106fd250e360860891f722141d248758b7217ea433c7cd2991207e2ca841c8d7b1f3435e48099e9a3d2c1bf47e590ea0d7a3e9c6a70cf912c624d849d0d9215c201dc03b003a006c94341dd87ce107a0edc1db016602c460e41db98a202bc6b741b9a9be0d7a0cbc1ef03b9064e3f588d883231f9447d40e38bba20ac48a88ce81c332941968c7c812b15e40dc403d922a213a01dc14d007e00ec01e80e101c607b40568019003a001400180010396065c0c8836306d60dd4a5a819314e22a3c1778aa90f86067440f87d31012058404a81c30aee164c2cc8aa5154206e62d184b0812b07b407180e1007a00ec01f81cb032e0644056814d06c652d40c98a8f05de2aa400080050006006c00c82e7152a0b8454b819d103e1f4c40481610a321334a578a9b128629c41bb836b059a02540dc86cd0da61b445508aab0b3214c409b87910ea61d5c25084c0812b07b407180e1007a00ec01f81cb032e0644056814d06c652d40c98a8f05de2aa41738a9514e20dd41b582cd00320074002800300020c041828a9115560674050859f103e2a740e287d3012a20240b0851903b62a8436985811869076e4a181370029064e1ba836b059a053400c801d003600dc002800300020ba417682e305e22d2c6008bfd17f6302429c8193027a3014369851f03720c045fc819d0142207c60187d30b02202461a816083731f0c15288670fc621d447c835f057a1caa050c1f10b3a02840e24191806e006c00e801903da038c070803d007600fc0e581970322076ca6381b88963145424485dd09622ab646788b7922a22da46ac7e911aa177254fd30109b24c6a549c309152506e60e5803b006e006c00e801903da038c070803d007e065c0c881db037202b454f4aa78bc2114a54fc037007600fc0a68a71062e52b20dcc0370036005c00e801903da038c070803d007600fc0e581970322076c5478a71152a53640dc94b103e2070c1bf859d0b3e09fc54e8aab15220c1454941b9839600ec01b801b003a00640f680e301c200f401f81970322076c54794b103712a4e2c386590472103442988a391ae228a0dcc1ed01c200ec0e58197006e006c00b801d0032038c01e803f0322076c54a94d914e207c454d8a8f029a03741bf827f050e09e45488aa715260c043e280b3153e2ab40dc81c50aee16642ce859f15422a7455586d70cb208e43bf94cd90a223a448c41b983e206e4a6d4aad8f8a0c040028003000216842e285bf155a2a8c196867529c25332a71c8090fa6207c0ce54e1859e1be41af948329bf21cca6ec921123d536e2398a950bf6144c29585370a622a8c554814715420b64007811d0da630d40538579154a0f9c2b654d98032006c002800300021ef43e387c90f962ab45558aa9060a1b4416c82a510ce1f8c43a835f065253360ce815f18bb207c62dc9071011076e01b801b003a00640f680e301c200f401d803f0396065c0c8814d015a07bc0ed81dd067e17842f185c7189e2b6c0598b1298ab4c742a99310989f00dc1ec44cf922a219a0c8c14d015a07cc0c8949b0a26)) (q (ReplayFast.packedGroup 6 0x1f242ff87c706e20da4a2483db286e0da479885ed0bca0dc462f4f1b8bfe17f43e487c706e20da4a248f1b00ee3cc47a383db0bda17941b8836918bf0be42b88f4918be155c72a5477a8ee089a78dc3db0bee17b43e687c90bfa0dec1b88f1aaa335464a8dc6790cee3f5aa8cc7cd2a0a19cc6b450439f42155c83c4f4787b617f43e687c90bee17b41bd8371286e01dc78dc245083a199a754c2491a7f189c3cc904298bf3d1c21386291e79194679785fd0f9a1f242fb85ed0cd2107c83884030ca129862ab8f1b0f9217dc2f6841d1f1210040a088018e8a3aa2328c1410f9a1f2475386731a6a1944754409190021f343e48d7918be3b5c0578a610126024475386591a7d50de2fe85f70bca546431084529d1f35bc74786751d191fd608781cb006202f400694370fe954663e687c70c461a6aa8bc1e902520b6c0c55515808609b404290048dbb1b7430455138f8a09cc31a86aeaa230a0407f550f8cfa0f84a1788e0aa1b16ec3dd550b8b82141aa84c48305120402a81c31f0f2553f623c858f0bf51ab63e286ac838f07c40e354f786161df2a7ac833102151ae0b882e31b3551062ef85e3083d508631c86a4a8230e1c233840c9c6b177471a81d8a0d7146c0a98186a07307a4183808503693f1e1b7836d08fa02740814fa98f82160c36b877e9ecb0034a35819c9df71b0c1c2811d097e127a743c07907e5366e29781949b271f243e3837106d20bcc7434c198bee17b41bd8371048a107ca3e4b958c4a1b1ca104905825216144824a6f91d6200e46b8802949f09d423780ea826704cc00a4a318c061baa3f6c58b1e1e1fb43bf48a59df6128c37448318b160c2c3bf81b30fdb246c3dec8d71061125635f86088273364c09c4249978a31340cd8e7a827317b412483810f961f242f281390f7a15bc36184950dd11ef609c85ed04920e043e587c90f8e179436087650c861ba41f6c4950ad904e609c87c90f8e1b043b341398bda0dc41be81c50f8e17dc1bd836907da39ec09c80ff1812293c626819b1e363cc404380b1015e050472e950504c21104a7a41398f8e39ec2f6837106fa07141f682490be617941bb83690f7a3ea43f681391f1e15447ca8837032a077c7b28b11189a05440a98e3320d639ca3f6c3810bee17b451847bd815a1f1c3e48e870616162c73d86cd07363f5c3de85e506fa0da40cd8c4d03be20dc53790570ef6154c2a58911208a1fb422188a51cba118c21a4a6f870217dc2f685570aaa40c4518c44307e60fe431e8420906f0e0408f86c328210fb63e38bc484930fb403d824914611fae3f5883694630fb403d85ed0f9a1f242fb8fc700f617dc2f6841f02821de4a20903887db17b41b8837d038a1f343e485f706f60da407f94f700fa51f41f583e907da54241308a6f0cd228c2537c5ed06e20df40e28fd70f921f1c5378bf70ca22e32537c37d181217dc1bd80ff1fae1f243e38b950ca229bc6cd8ed9010a02cc7894b959fae1f1c6a08cf91832355433b819b1f4128c61bd836904c217dc1be80ff0f8e3c9c7a2906904a628c45ca808519f151f63e687c9028219bc3bc9502996351f435746339fae1f2c3e38e850c6632c2124c5f70bda10741bd837129fa0922a84c7cd0f8e541e310869aaa0b1f1c6b655038f8e0dec1b88f27048a53eea7d89f5011a289aa7dc08701122e3209cc5f70bda107409c54f99f1e100c78d46a386e20dec11f87cd0f92050433787790d4553d62fb85ed083953ae0468f26a9931b4416c82a4a0972344825483f91d220fa482c1eb120950f637982caa0d713ec165481591fa2052826c173002921de43b835e90030df4400484f909e24543fe504b8b0e1772802c1eb031603bc7f3c81511fa1ffa45dc4b30fd31fa445d486f8fd621ba7ebc7c70f9a0dc41b482f31d013ef632384209033235c40c4fb980f600527d5c17129353c3e18581b49e17047424e4f098da253aa3f1c7e31e163fcc1e090009dff1f343e486689d83177407587e711a538d641988cc99d7177440a88fd11a1200603b8c088fcf1f9c4004833924220ca4e0ce351171244e2aa85511f1d24160c5882b036923be380864f90ba04fe48388ee827304e43e487cb0f9a1ba43018667120a1f343e481390f961ba4301866719d6050209cc1410f9a1f243e385f30bca128c25f81390702180430289c11386199c3279023209a3f9c77d850720d6135c4de4139897e1f343e485f70bca0dec1b88369027e18a4489866f29f2199ca64863b0c7a04e4760823e9227244c0a04efb82321f2c3e487c70d7e1c6c38e86eb099a0acc149848b288a0a326abc7cb0f8e355a751c2bb1c653a863e587c70c4a1c726abc5050e3504fe2fb85f307a604fa402c18d023605f209fc141100a04fc489d4f50ef2241209fc7cd0f9219bca7c813f027253f402c8091002920160a087cd0f961f243e385f70be617b42f2837b06ee355c1ea8efb0fc63a8475188050cce18ec31e8603044250f465f856b0c66412c74e48058be617dc1ea880506f60ddc11089128fc73c2c1e387e29df7355c2f985f707aa1f343e587c706f60ddc7848ff320020f047508ea30c66088465f48058f9a1f243e38ea50c9e3a823bcc7cd0f921f1c3bc88051df53b0600a807708ae09841da8211099a0acc7d58ec10c3a3f5c7dc8fbd1df31544a234ec19ff6) (ReplayFast.packedGroup 6 0xd7c2ee819310f93c36308861727c521ce439835e9d730d7c43f887c9d530a441148861a93a2182005c621089e0ed2004c07701e2029a003c4d70aa2002c003800908b70f94a4c848e8017135c2a8845b0016517a753c60f0c22182c975445b89ae1544a13445588b6178c22a47f580d61fd242ac92110a93a8e08c848a9d1f0a642558dda9d0b047c1654e5d8d921822719c033284d226e3a5949311351f5e3eb800c9afb505442e4d7b8aaa12326bcc555091d1fe646587f89adf13841d34d658aaa503a3eac7d5001934fe39286fe99f3418c307901091e7237c479490b91be242a67bc03328b133d61b4837105f1317e1d38c21a82a2112489c91329de3e5260cc5ed0bca15c2604c7990aaa39ea5c9c7cd1ce9237646e888691e31f343e38e8e91bb23c446e4b91a8720f92530c7990e95296e0329452945f01cc47dc55707c9236e1188226908f01d4a3340918f8e17fc2fe87c928860242324c4d9006a1de2319c74b28f6123a048c8db0c4e02441b8836905f2188c3e3864911f6211c3cc8d6d040a18ca423c5ff0f961f247d38fed2832045442388f110be0a3c149944b0dd641f247dc5ff0f961f247d08fe92832045442388f110be0a3c30682930dd641ca324c62711b618a4048837106d20be447d8a2f0f961f1c2fb85f320561e643244a2f8f9a17dc2f98a2d0f3219d4a3083d31c7d28b63e587c71fae18ac74248fb8122188c307900691b719440484885806a213627087788c933f5c742863107a6390a048c37106d20be431186290c4e419c83190610f323f5c6c98f9900e23f940488115056619223f7c84d0e9621c448746498bfa1f343e482910c92218482d88df0cd221241f4c22b044d02463e387cb20c641843cc8e85012218042f985e51c660fa437b8e7328b6141a3bcc3a70d47003444289070fa119fe48388fa8ca3183c80a441f89ae511a1f7c7990cfd0fae3e687cb1af635e43188d6e87d341847bc8fe50f323a8a1bec90711b5091630587ee828301d4a1840918bfe17f43e687c90f8e0df42fb85ed0bca0dec1b88369028202b4311826107d21d943b18c35012201e41f783eb01fe0714333824528fa28b43e687c90bfa1f1c2ff83e90ec602441f586670c46508a048c37b028202b41b4862304c2024403087cd0f96107c81e82530c5208a481a9019108a00cc21889071af235ec442863107450fa60a080ad0c4617f43e687c90bee17941f486690ca21a8c31484588d470dc41be8079015a0dec1b482f91812098435183eb0ef2094c60c47798bda0dc41be81c51f421de45c08c0d0336348a351c5ed06e20df40e280ad06f617dc07f836905f2302413087cd0f9251f43518a2d84a6296c5178d791afa28b47868b90945f19cc51780b11841296e67a867319e51a8e2f6837106fa071479487791a362e040438a1a8ca30dc41b482f906f60504056862304c2024420f865087d3050405685fd0f9a1f241bd83710d46107c03c83e914b51a8e530837106d20be40a080ad06f6188c1308b932a0a1a8c60cd5191ac91a8e3e486a320f12e4e311814104a63f22328c651207929862fe87cd0f9217b42f2837b06e215c41f5807914b7199c122409186f60504056836907b650dc1308a6100c217fc2fe87cd0f921f1c03e8a5b0ec614f45c983e51136232c4258227045208ac129866920d219340484b93885a10a4314902694b70dec056836904c20f6c2f685e506e20be42b88a5b1aca3954129904294b70f6c2f685e50ae20df40568c09085a410c62280b71acd05060a08b9300f617dc2f28a5a9727050453085ff0bfa1f343e487c706fa17dc2f6837b06e20da479f807907d20fbc07f8f13038a199c3b182451e8a3d2417c947d046a348c3a28d2694c317dc2f283db14b7188c31484509003100c11a9476883f17dc2f2943708ad05060a0841f0bfe17f43e487c706e20da4311944900f640f47c785ed06e20df403b81c50f8e17941b482f90ae2411432880cb1d5119468228d3f0ca11a8e6b387451ad519463e38fd72a0a19dc72e441f9e72183c7a1414180c217fc2fe87cd0f921f1c2fb85ed07b63c6c3348c5f00ee107c31186510ec614f435181412866226c465884b044e08a43bc86790cea3a9a3bccf29046a41a2351c5ed06e20df40e285fd0f9a1f2433483db00c23d1c40086a30496519c31484271e46100c81146a38bfa1f343e4866910020f6c03087790d46296ca338cf70ce63c9c0468b9294b71f3433c867528ea2f7c32c94ea8d4717f43e687c90cd217dc2f6841f0d451de63e682271096232c44d83e50ef219cc33c8cf490033ca420190688ef31f1c7eb877929e633e2328c6230bda0dc403b85fd0f9a1f2433485f707b6107c2f2836905f215c45308e4b20861944a8c80c114b519462fe87cd0f9219a42fb83db0bda107c0a088010ca129861ed85ed0bca15c41b8837d038a1f343e38f311e8e155c72a8e75177a39ec6918673011a3ca252dc3db0bda0dc41be81c5183217dc20f87c90bca0da417c857114c23cbc68d8a5b0e8a393a52dc7cd0f923ae45eb8ebb1e1a296a797c3db0bda17dc20f8f2f20e208d468d4a6187b617b42f2857106e20df40e285f7083e1f343e48f3114c23d1c2ab8e75177a39e47868a489e8f53e47cf4a6187b617b42f285711a460f745304f319e5e100c8384c5f8bfa))) (q (q (ReplayFast.packedGroup 6 0x17941b486c30d7e363c20e809f01323cdc00a811b0a16077c1da80d308ad363e35f86c30d823f0c3e487cd0c06199c1bd84171e5641546c790569e6f0ddc1b882a92a013cae3e487cd0c06199c20b86bf0d823f0c334822b06f60244831860f1fca183c08c90672a963cac6c7c799027123c608c87cb0f92363ca288d908fc705cc0ef43eba82608a21bdcff32a9a17cc2fb83d32a8e17942288fc311e21f8c21383eb200218741bd47e3a06a40641dd8ff487d717cc2fb83d32a8e1794aa684511f8623c43f183eb1f9217cc2fb83d32a8e1794aa684511f8623c42f682531e7a3cdc1dd8f429e7b17cc2fb83d32a8e1794aa684511f8623c43f182531e7a3f26a1a94da9f87551c7e44fb78c761d8a518ca310cd10dee1bd837706e20da47e194d107763eda6bac63d00f2105c1fa48f18f9a1f1c478951b1ae619cc6ba501d80ce08927f9cff3203955361b887cd0f9218f4334837b0cce105c11f554b80ce21f27f9c60f1fe55526017952eaa8f02443e687c70c721a72aa2c6990f75550e172873eaa8307b446788cd0fce20540768355031554fe0e081c5062e051aa9ec59906220712a9dc58d0ae154e60689532aa6f077c0f0811b1f7154d61308279041d54ce19f81e0aa63015417681989e7314c429483ac9e6f3cdc79c85faaa5f1a8c1d1552d8496418aa95c42707c1192e213864a9ef317142284f779ef23ddc1bf5529885a094c3255527a9ca1f92a92c7dd044d548e08f9250aa430aec0888290aa3f1af41b68794aa3b1f5c411819eaa330c5413b837eaa2f18841d855158fba0892a89c6150c26182c9d455118c164e02a87c47b0d7954362978506aa13185430593988ed311d41d8467d865a06e60dc87a08caf1da444e464d84220acc148464b80ea193432586570cfa0894a81c7e111c553e600e802d0fa953dea1d87d6a9e753cc00e8019239953ce8568027212553be364849f093a13ac2b254ed821e0032a75c76d0ec60c4c3ca54e985ca1cf2a70c22729a7218414754c9804e472a25ec11d097a127aa61c53d099a5272a5ec47f0a620f4a2b2c55f0aca17eaa54c76b0f2a0d843dd549d8d921282a49c02d00321f5aa46c3e529035264246547d8956122a81ec55320791fe63fc884aa8eb22c4245464d80ea1932a35c60b25d119361f0950f113a19343b4c7e104491d9e3b486030ecd519e1298224a04f006c813546198b6059241ac83506bd516e21181c901b5514e30a92e2a8973e843d05425806610a4a1283e0a89320343eb544380561f6aa1bc7db2863218c146542785c20b2aa11c53b028d50462cf831f038d50363d5869aa0fb23e4a72877aa0f300d41d250698c1641a2839d0a1003a48ca838c4d709b648d2835c119259d41a630b861525d1418e1598210a0c30f94822c4cd08460ed2821c55307620ecc21184cd207b0f94a4c8f94a057154c7ca94992865409e01687daa047097c1064fed863a1e527ebc0750aa63e54457944728260acc114824b04213ea636087830ed53e7e08c80751f3d3e9e0c681449f432354494467f8cfe1f427cfc55307ca3e66148886511393e562a9940e9f1f1aac787c8e7119d3c262c7856e9adf0ca4a7040e383d2038a490c46d2a291fb60f487ec922b0c0ca5e49078f8253a2258c385096124160f4948091fb00d46b748e98a422412418c1e91061237e0f4948c91b31484a8b48d7860a5322469c1eb20d523462c0941091971f04a7b48c98f863c2243fc1e91e1d1cbe3e1872e8e5b1f0c39641b383d206ca0dac1e903691e7e3df879e8f431efc3d0479d8f7e1e72074c1ed01d11cae3e1872a81df07b407740eb83da03aa357c7c50d5d062e0f5818a830f07ac0c3418983d606223bdc7c10ef51dfe3e0877e8eef1f043bb477d8f821df2355c7c50d55216e43f885a9123235c464487191ae224241ac8d710690036438800c90cb21c4432482790e2209a407c871101d20964658824915323a445448a191d2228242bc8e910ad21464748850918323f446048b991fa22e2447c8fd111d21b647e886c913f245444f48c79242231a411c8df10451fc648387f08bbb23642ee48cf91a61772466c8d10bb921ee46785dc90f323342ee435f90f60d7a3efc87906bd00363ef800c8fa31f4400641d783ce075a076c1ed01d907660f381d888d711aca894f498f8e54327a3c7cb29a53d163e495029e7f07d4a884d9b83e6366a743c3831d0d3cc61828fa8949f07b45274f2f8f8a53b26abc0911aad3c2e1c28f0a98a307c46284c3583de30d240fc479103d3ca63e494a89e4f0b9ca61410383ea040a07ec1f501f904060fa810081ff07d407f41c183e207020dfc1f1037d07160f881c487eb0e0c1fa41e383de078a0efc1ef03bd1aee3e686ba8d731f3435c46b78f9a1ada24ec3850939126e1c2849a89330e1424c4f238f8a50321d9c38107650ebe1c083ae87630e041d8449f870a127a250c38509410fc61c183f087f30e0c1fc419983e606620cac1f303290fce1c183f287ef0e0c1fb47958f921e523a0c7cb0e811eee3e387ba8e7f1f2c39f473d8f961cf239dc7cb0e751ce63e5873883c307bc0f047b98f8e1ee23dbc7c70f6d1ed63e387b48f671f1c3d947938f921e4a3c8c7c90f211e3e3e4878e9e3707d4a844f1383e651aa050c31b014120f647e883c90fb0a4443082268327) (ReplayFast.packedGroup 6 0xa3c246829309460522ac9c5c90f6d56462f085e307b20eba821c64329d53d0e23886c91e861b24a4e9043093d563e254848cab1b19041fc547b891a51ec3a4558b89b6244aa58c7a52961562630c8fcb8c3a3f2aac3c1f503de110c06a4f9d9f0e18547ce5585852a0a3aac1c81510ed56067d281b4aaff0c2c3bd557da9ee0a42092c125024e0a2aabdc21f00be55e6171820eaaaf11dcaab42e785ce0b7c1074d638c060c5418c866c848f16342db8d628487090c1b68246aaef0044142827901ad55d61c083830d1611d42284fe785ba149c0c485119fce03b2286c5110bc21432ab9c0af06560762ab8c4690b022332ab7c2dd0e5535ee08b8d7aaadb14c429483b2aad7177c2f584569e7b0fdc21c843f1e7a164c2b755698c5201dc12d80d306760842433c07b08860fd23b4c8670ed21af2ab3c27d20ae541482a50238c46408aab2c6272971558e2968738aac30b14108555f89b2122a025c213009555761ec83b2aab70d0c2e481e0aab316443c954c188f25304210555784f6032407f47618b761d843db54d186825342aaac7670eda1b043ca55538b8a554619e87b6aa9f1a6c352954d84fa1af2aa3c3b1076a21d62db8874aa37170ca99548d8aa25232a8cc3710ef5541623f86baaa03188c12f8210a9fb4d441de9342a9df154424754e988e2115aa6fc04f03311c7638e87210a5a1d02a6dc5c50f7153462e29544a9270bb40bc548b8c520842a38c55108b551be26b903ca8cb15a4a4e54518f46202a43ac52b10e9513eaa187070c1105de19d81770b86078aa0ec33b0b8e115422b81e30c5211cc0bb83b2a0cf171c2e486a484ff09fc18782faa0c7155c3a54fb38c4a3eca82dc8b50915415e23a868f04fa1aea82ac6290761414e2fe866d0cd211ec35d504f8b86065a821c529208316fc17e50358c3a40c630791d2a03315a41fb5015866a16f40ef501180ee03c400480a5201b0c6c0e150078e1e53a2800c52d0e7d3fee29484910a153fd608f84ff0d8e12727f9c2ef0e813fa6093851b030d3f960b681949fc70b64368872a8e33170438c4fdf81b23f662e181770676077a38cc33d0e321eda7e6c53b05e206627e4c53b03293f0e4a187949f6714141da4fa59056061a7c4c53b0e813dd65598c9302522daa7b5c6c529153d0e2c78595093d3cf605480a50502040279bc64100f210541fa4f2b80621fcc62d80bd208a0592048c0912a312a5e04894ee8acb02442b24875812253f22fdc09110e90dfe0488a9685fb02442fd42fb81220dfa157c2fb06c20bf2156c2af06d60ab20b5c16b1b353c9e61083a29dff00cc1d14ea18a7a108c1fc4ba59bda2bc40948ba49b333b8c6fc812b168535b60cd8bc29ad735ac6b687451acd365ea22828e9b2716d41978aa49b1f0cbc3d04d8da92620340af4d838b6a0cbc0c94d63892215b26b0c0f100b1355e125864c99f3092c7544cf59212504c11386590e9109160c28b0881230244122905b0c2a4002652c4fd094130662ab8846972b06444664b9380da02ea516d4150745244e3cc863291e3090405548a580d600c4a3247ef8ff202f23e6cc431866055454c47cb8e8a31323e4c04320091f1e03990428df71b1428542458122091232bc7990df5194603a946f0271024604894de8bef01d4a3840998232513a048c7cb012217dc03a863b0132092c3e687c90f8e1834334866704560fec112884b285e50cc29e85530ec61b047d245f78bee1942048c5f70ca21f2c04890530c76026412587cd0f921f1c3608eff0cce1d8c11583fb0a7a50cc03a8656812318ec364838501211f2eaa6860f1fe91c4e31c86088bef1d0caa68c1919ea1c4c3e58b930c5617da3e5c7cd0f961f243a28e7f0c563a0a389c74319ea28b22fbc7cb1ced17b60e580bc86f71fbc11443699216212204cc3690c7a02621b4c3690c76026604c837b07020246048860886d30da42f645f3884650d22f6d0150c1e419a1b4d54706d2401caa38ca48bcb118c1b8d4e510f50da61b4837119f10ddea0e884a86e31d0c1bd85ed0bca2e542b585f30e2640d21b4c37b2a8e0244379879929b608441c080910bee17941bb836905960dc47a6811f2836115a1b8c74306e20da417a87c70bda17942b589131cf51c4e04c837b172a02443e587c90be63f7c818860d114a41022f9c09906f63a846ab80910f8e1f2c38d84cd05662e54aa387cd0f9201d42f9904f1fc63dd4754887d0522546c11588630cde50bc1fd81388be701d42a894471fd23dac089848f115e225c1f2951b1b1904e603a83e0813304e404c8d9282731c4c7e185f32a3602641bd809104220acc36187cd0f92180c3338d8f1fb23fec09c84171fea3e7c7c44713813240322f9c37b0122084410680991f861f343e486030cd2199c3e585f30bda358c6c7900d0e2640443cc8d99202a365c36484c11e4e360c36b8d608e27403404887c90be617b45ca86c50e263fec26090151fb20ed479583e711e21d146c584891b0936666c7900d0e4a40026c9c61b1f65363e36086bf1b1e40526b1c091041a02643e687c90c0619a43e587c706e20da46c98d991ac6403436082f52a09358e36686d11e4e358a795cffb0bda17947fa856b0aa223c26c7c7992021027e1f3856a8133026430c8fcc81331f343e486030cd2199c1bd83812a8e02442fb85f30bda)) (q (ReplayFast.packedGroup 6 0xdbc2fc85ef0afa2f0c3c9874f07ae188434a80d91e8218c41e98bb28d2f06b40cd81f103a22e3c0fa89e90b520d342f3836f0bde0d9c3dd87b90d2e1bcc5e085270dba15f45e187950e9e1b341eb956f0e2a1c5c47b8bbb175220cc0ad957283a307340d6819b0bce07c41b381d10f761ee4379869717821b742be8bc30e9e56ec1eb46dd835a0d3429382dd03ea07c40cd89e908de09d43e281cd0b5207941b785ef06f2064c46a89010e561b343ca824118391a5e1b381f103360d341ba81ef06de0de40f995cb2baa2ea40bf81511ef63df43538f7683a307d40f8819b13d211bc3e285a9069a079433886930d2e1a645db80b107ae07445e095cb2baa2ea45dd81510a3638d20e8c52703a10f5e0f8895906de17bc2be857917862ee40eac6dd0f2907460fa81f113d211bc13a87c50bea07942fc88d510f21774475947905621ab421b80ed0c620e6c01b83d7176507360fa81f1035a066c4f4834d03de0d2419781d1039a0cac1938249171e2ea4ae195cb177e2f042378fe70082080c5b641ad8bf20de40d695c483a716d46c741cfa0fa1cba0d6c1f316123f0c73b852705ba3c040f88bbd03ea29240f78c4506ea07941bc827508de073c0d781a9035a401401b8041044232b20e7c1f3161207d452481ef188a07440e6832b064e3f9c6b38e0d0082080c65641af839e11bc13a819306be06ac0d788031032293c0e58186839f09d40ea81d3039e0d7c40188192b913f0e78081f3161207c40fa8a4903de311407385f52ba2575c16d82d105ae32b47068db72b82572c73a824908de16d47f981f3161207c45de81e50d9a1b943718e611cf2161429095189e03266c0f780e703e20dbc2fc85ef06f21f143df87c11e0239d41248e790e9e1ae43428fc2abaf5774ae895d703e62c240f88bbd03ea292407385f506ea07941af87e510325394aed8cad0082236473095d90e81576eaee95d12bae07d452480e72b82576c2378e74abbb07bc62281f1065e0c9c12495cb1c1957460f88bbd06de17bc181830b1b6e574473c55db83e62c240f88bbd03de31142fa81e506be1f9440c94e51fe6576473085850a4204a40c981cf030d576636686e11cf2162c3bd55d783ea292413a95c11ce957562fa83752ba71c2c39f55d18dc61e52ae7c5f506ea1cfaae5c5f506ea1c3439f55c38bf20de434686b8ab0701fc2104d6b83161f3601b8220868f010413895830315039e2f383670e8635ac3db83470e1a1c2c07381ef03e617bc1b787430f2607d40f281f10bf20de46228a491cf22ef45848e6b1c1a1f042c5830b0a3616bc16883270d7a39d413a846f0325039e3a185e706ce1edc37987b90bde0dbc3c981ef03ca07cc2a285550a9e0d346b687c101ce066cae587cd1886146c462c8cd0eeb230427340e78f8207bc0f9817f03ea07940f88b5313d22ea45dd815105a20c9c28d84e71ef6231445f8775103621cc43c80e703110d1e6b595c30e86179c1b387b70de61ee40fa81f117820d1cae795cb033627a42378465177e1a2c5db55cf869a149c16e85ef06de1d0c3c98d6d0f82153c2a281f503ca07c42fc837911aa240435e872b0ee6064cae6819b13d209d45df55cd83ea07bc4fe8275188d0d1e2f7836f0e861e4c6b6834d0bce0d9c3dc86710f6e1bccae68346978307bc0f88c4903362f026b6c1ef03e235b2ae6c1f503e2572c0cd832b13d22e3c237868d177d572e0fa81ef13fa11bc2328c470d1630fa1a6c1ef03e207cc53e819b15310d1e1a48347069a153c2a281ef03ca07c42fc83790a4e235448088eb0d7a1cac3b786ab188e066c5df55c38e86179c1b38d6b0f7219c43db86f30bde0dbc3c981f503de07942fc837903e61af4ae38c45149239e45848e771cea1f0418582dd0a4e09d423795c30562206c75c81d1039a572652781a7030d571e0f88bbcab87240c476872b0ede1aaa7d0c7c305ba149c5ca872c9ad717bc1b787430f2607d40f781f10bf20de412495bf149235ac7d082752b893e860f88bbd0bde0dbc3a187931cf2162c18581ef188a16d419787bf03ca17e41bc8fa11d7224aca4186f32b86571635e8e74ab8707940f98b0903ea29242fa837508de064c293873f1ced3e860f78c450b6a0cbc0f98b0903ea29243df85f506ea079416882dd05ae383473b8db72b8239d4237873f2b5e1bcc3878e61290639ac28a8fa0ab8317e41bc86bc9ad717bc1b787430f2607bc0f882492b7e2ef473c830b188a16d419781f514921efc2fc83790ce21ae473a867504ea11bc6b581f3161207d452481ef188a07941bc836704c202b441a8e0d040632b402082db01da1f9c3ef483582a20b4441a81d8ab7f07bc0f887451adb35b46254135826a065247dc0730aae23ec3cc889aab7b042408b91d0ab770d0434b86270f753ea62c78fa8ab7356dc8ec84a925dd56de25384ab23995576ad1955c96ab07a40f681e713c201445aa55b58b6e1422ad9c821033d56c608781609fd73fac14b8fceab5f0bac3728740ab5b01ac08a800cab570464a6355a9a95e21d4a8b55a780e20032ad2c2c92a0140f6039903cab470ecc23983b4ab430c5415454d58d8a18ec3b647ef8fde08a26bccd790aaa5352acfc3f708e20fe2acec63b0d821e043b5480180ce2002acdc68708eb11d435d5599805610b45c85597913a0f92acac85f115e) (ReplayFast.packedGroup 6 0x3cbc5df865f1ada15f43bb437583de07c45a985a903ea27a41a682dd0a4e1f0c0f284690af6235448083470e5d0dbe0f781f101ce2d4c2d481f513d211441a680e517820b7429387c30dba1b3406c864703ca155c2a2836f176a11a446a887b1202227c397860f08110dbe228854503de07c40738b530b5207d44f4834d01ca2f0429387c30dba1b3406c864703ca0dbc47c890129ca23542378bbf0cbe198c6b68c1d0efd0dbe0738451069a03945e082dd0a4e036436e959d0d9a179c0f781f106ce1cac39786f30c561edc5df82490cbe56fa073c451069a03945e082dd0a4e1f0c06c864703ea07bc0f2819b0afe27f40738d6d06de155c2a78375187a197c623862b08de3c3c797437588d2021c43d889f08150dbe0f781f513fa036436e959d0d9a191c0f883470e5e23fc4738f2f188e197c33080ab187a30340448f2c868f183c80940e783de07d4228819b13fa15fc1a680e517820b7429387c301b21b74ace86cd0c8e179c0f281f10bf20de41b3830b0efe241c4888917123618aca6e8191188e1cac35d86f30ce21edc12480e70b4e1e8446a832d08ca306c82b8c3e81cb036436e959d0d9a1144323837503de07c41b7837906ce18b41a68347033615fc4b4874f049203946b695bf06161ddc48b886911721f2c6208521025212d430e8fd48f971b340f786e5184e049c16b82a50c3a404a072c1ef03e2114406c959d068e066c4b4874f0492169c3df81f513fa15fc1a686cd03ca07cc37086e302963104613852102520b5c072434788a20d3406c959d0d9a191c0fa81ef03ca07c40f9895913d22d4c3a785a904921efc3e586e10dc6052c5dc8b990af2148416b812b01cb3d8c2ab85551eaa12cc31e8347117a22dc78a881b10f603940c547cb83de07c45a9832f0b5217d41ba8d6d2b7e15f43bb8711922253743cf86f30e7d18b60f781f108a2036436e959d13361d3c124862d0c22573c35f86270e2218c43048e750c7a1f2a388c5f906f21afc31886ba8c5b07bc0f8845101b21b74ace899b0e9e0924388862c8f97419482f90330cea19cc60c474f8bce0d9c3dc87b70e1218e424a471183e22ef41ba836f06f20d9c0f986e10dc6052c7308db7025a2022316c3750bea39e439f86dd0d9a07c45de858b01b2191c185877f1222537448e81ef188a16d477e84512bba07d452481f3161207942fc83790de6520c7e086710d7639d413a862d0cea3ae46568d6705a2080c388471580e6154cad5471188a207bc0f88e0d1866066c5d446dd8dba3f2c80546dd8c1a18647fe46b980f20fda355c7bb0ecd1a9e31386088d2f187c24a46318c3e1c4a2f7c2750d55153632d86088a1f09d42378f8e88a33e5c3078f8687af1e6438043a98c7a0d1e03c841707ed0756085958483a304443ed41cd85b60d1a0d6c2d711d1039e3e58c4481b33e740fa81ef0bf20de406c89fd03a257040d6834d01ce2f0429381e503de07c406c8b530afe07340ea82490b4e2354475890105ba07d44fe8c4707521cbc3098f2e875307bc06c81ad01ce2f043158c4683ab06b41a680e7178207bc0f880d916a615fc2f381e50bf20de41b381d507521ae43dd8c470de618ac7d043a98bf20de435e81ef01b219c40e681ad069a039c5e0852703e22d4c2bf81e503aa23544758c472b9a18ac35641d5835a039c5e081ef01b225a42f383670b4615342a585a5188630fc1eb8c4708a21a4434a83a903aa1edc388860883ab1e940ea43a983de0ea42208c3b0c6240ca0eac5f50bce0dbc2f785070a1e1b2408f876b03aa127a228c1ef12d2179c1b387bb0f721c5438884510c861822228c5e70bf2114427d902c87af17e41bc868b0d71039e0e681ef01b206b40f883d70d2e039c2d185a71886575412441cd83de03642fc83790f8a073234bc1ef01b207c45a981ad069a17d41ba85210a36310462195d504925704ae686970e7e1d04ad7870f0dc2309c6198d6d060a049c16b832912091a5e0f781f513fa07c45a985f90bde01fc043842118790f5e0f781f513fa17e41bc81d188de0732073c1ad03de07c406c8b530afe079446a887b123622dc07341cd8d7a311a073c1ad03de07c406c8b530afe0d3407385f506ea07343668740839b07bc0f88b5306de17bc0f9957f18961e5437086e31882052c09484b50c2a3d7a06cc1ad069a07d40f781e503e20dbc2f781f3033616a44f480d904921efcae08bbf08de07343c987952aaa1b3432181d117821b843718bb91732052c2bc8521025621ec7aa88b70aa612ca0e8c1f1035a066cae08bbf0b5207bc06c82490f7e07d44f4846f0bde0dbc0e687950d9a1e4caaa8643069a0b74293862b03ca40cc3978543172907360e681f1035a066cae08bbf01b2039c3b3906f20ee1a9c83241cd83ea07c40d6819b13d257045df846f03de036412487bf039a16a41a680e70bea0dd40f2836f0bde19c43d0892907ae1e4c6b6857d11aa149c5e081d10e810f5e1b785ef0c7e55520e8c6cd1246539449481e503e215f43bd88d5060a14845cc86e5177103660f881ad033617e41bc80d90d7a2efa06cc1cd03e206b40cd834d01ce17d41ba81ef03e6074434b80d91782572caea8ba902fe05447bf87a50e7d036633881f503e2066c4f48b8f015e11bc13a87c50b520d340f2852701b2235442c825481b307c42fa81f503de)))) (q (q (q (ReplayFast.packedGroup 6 0x415443a87deac130aec1eb5547aa8e0fe2797c8670886415479787deac0f491c08d91deac0b419c0ef5603a6b204748f0542d80e6154ca164f7d80e63df2b00d2d5023e48c2acbd247023e4d029b3d24f023e4d9a3b6c56d0ed955ce03984292ae6565aaffc2e50e8157f60f388d49c6710a471955fba51a047c91455f9a5ce047c91955f79142233aafad5f5023e046c8fa55f5a4b204748d8522fa58a047c91755f3a4ae046c8f951f9a73604748fc545b8496516aaf8c4d91f2957be40a818a954b573c430943e8cf72a9433d55cf80e2089a935d5cf023a046c93555cfa40e047c8da522d80e2573a8e1d1c3245957b61d08f94abd7474c08e9312abd3475408d923cabcf4c5408f923cabcb22e425955e3a39e046c91b4895806a1a8c83c43e1912a0f82a6cc0332b5a5362824d04720922332a6cc429113a5362af0c0290046445aaefd1cf023a4c12882c06700e24412aeed5d7222543be01190eeabb708d411355d98b8e077aaebc021003e47329bbc29f26ed43be01390eeabab07dc10b55d180ca0032a2bd07928ae3deaae7c1d12b5d43de87b8023003e480287bd147004e43da448c8911235573640d891cab9701943ed55c9a6820474ae055c7a50e00948e055c58346209443155c385320a3aae0d2cf004a477aadfd1fd004a4bbaa64c02929914766014802723b156ee01a843104a6072c3f75531805e54c2ad7c84b044d565625b8498ab27092c1bc558f801e105435c85930151561e019806b0fb5561610882e1041955fe1429536a8c3518442e556f839655baab9c0332ae555d68e9811b247555ce035800c99f3083c10682b319f152fea5f91d8aae30b0c108556f820a1fcc62d80bd2a5a05928e1c11b2385557e926811b23c955561dd90b4aa8b1364a2343a589ae0e92a9bc20d04220b841105531806a428aa91d52326d153b691f811b23ad52fe08d9240a963055ca2348ef857623baa49c865121d517601a945ca91303c4a444efd8aa601cc77e40a78482029aa44cd610aeb15d402d4f299e521daaa3bc01b004a425a1d3c4d9006a0e9aa2ec4d928ba3deaa37c33f03bd41e626c9078a88b52dc0ca853900b5509e29484c2814f028c053859d0385509626687dea0fb01e420882fd08720fd283bc2830512029a837c3f907ea16dc7845065887e104282fc2e90a5e526a82dc1a50341410e29484caa083136401a945e83a300d40e84d8383ce360a819c47d083540b6a22848aa0330b1c809c25d0421402e0208a349e830cc417d441188223d02803c211284e08327fdc3cf00b13f9e1988fe69fd32e646db819b184d3f9e199948a9fcb0fe4acf90409fab36c41ce8dac9f970b04a49820e9f930ccc1084fc38bbe17842654fa18f4a1d8a7cec21f041d3e5e3928dba984b369c612815315c52a5654a8c2d02a22bb27c7c2e303292a560ad815515293e26052831b014d3e1e21388fa847b08f411d82fa9eff042c1474f7d8aa60f8a7bdc1132abd3dde22083f92b520fd27b5d185094e45f27b1c58d0b2a0fda7afc5330e713d0e03994ec887701e421d841107e901360c1804c89df13bc24e4ea1874e3a8424749058ad224147a183f8899314141d944c7899217a42634f5580e253dca1f4f4585221d2c15987970e413d0620a82fc8133155404c4f2f90ea0fe2796c0790ad224141d4841520853c5629783ac9e1f044c01a84d92b4e416a780c1a5045602a277ec8b10919360e3df8d82906b07ac41a4e4b823256526b7c7bf1add0dbe0f6836e8a1f07b428741cd83da07323f7c06d0fdd364e0f38d929b1f0e0ca9b4d7983da55c26b6c07328dd32c608b8d78924301bca1247ed8a4a2482228c30b0fd909a613a845083df09a40f74cad80ea51da652c11b0029310e086958e983b18fc7b54bc185ae3fa2418c7c110610d9e371836697770bbc0fa45ef88de17ba09ac53502692e5631f94b096db149cab74a6f823e3292527c2e31fc9241e2db8ffa920b190c80c48f78d8a5222465c3412a8921fe2c588ca90b3162c43f480980f6561a3efc62907691f2e2e295748ec30d0cac947538c520eca3a7c5371fe51b9e1788f888dbb14b4803466585e23f22316c3370ec118ae29c95308bf3167c7a2457585da06522b9c47701fd153e1c094be88a311bc0758a6f0bdd0e4e2ba85df0ae50de631382c904210d9e18c82eb069b1e442f48740849316443c841f58a661d020f9c3130ea61e420f8c1eb05ae1f920f7c6770d5906c60c584b5035f22dc40940e78d8a52ca072c58b0efd036622880d903ea07bc0f281f103e61b74366959d01ca039c73b87c306ce266c6228b0914920d3429382490b6a06bc1838303036206a41858d231b6e39e437386651cc2392c1c9957106eb22e425a41af81ce07bc62281f108a2036436e959d13360d34124832f01ca39dc0f98b0905ba149c0fa8a4906ce1f0c366864703ca06bc691826d010a21dc3ef819110a21cbc3088238835f039c0f2845103de31140fa8a4906ce07cc58480e51cee1f0c16e81f101b21b74ace899b069a09241978527035e39d42da86cd0c8e19843318e791c96162c3bf846906e10dbe13a846f19610d9e07395c6869b179c1b387b90f6e0d1e35f863081cf039406c86dd2b3a1b34228864703ea07c41a68bc10a4e0b7407389e906de0dd45da83470e5e23e447f94e511ce) (ReplayFast.packedGroup 6 0x183c97c41ab8d7e1a9a0d4c0710aaa35ec457947b1042504c52d81a12832089c0d581a904ca1dfca668238a79715542a993caac53109ca4c56178aaa4f2a837c48720dd584e30c92dcac17186430e92dca58301c403a92c0abd3154ca15484f909e08e2af1c285020156262e087b2aaeb15541299492a97f17fc3c0959d0eca414c1b28f48a9271e641bd54618c1e187496b5281849650628e1c60f253941be30e80d91fa3183c96b4f83a9261d2a658c7811961036630e80d908713dae1a187ba9ed3183caba4f63803a42e2658c6ef0dd63d8cb2748978fae50eca9048838576136c75f47eb80263da22f3c61d07af183c99240d98c52187406c439984a650620abc157196103661eb839901b2179c06c8615108e01c444182bb09b6548475f944710ba218c29e88b31d46129c44b87eb1e97183c99347eb8026003c32186092c2e0fe43608f6b08461faa44bd3092622470c9864883801e4ccc9878fd1265a18f4b0596170846590c8c345e7829a004c00785e72c260414423930f28c245ea1ebc39901b2187430a9291252e0aec26d8883252622048e1929907ae193ca90488389b60aec30a9291002619c431c86091f063be494c86c11103186494a43998c5241bc7a580d91106225c30e839900e258321ccc4a9004e185400788811166310c6bd8ea30a7a13341d983b707320fec1fb863d0c864cba441c8970c3a1854948863d2c2e45cc441810500da58a244bc8970c3a12a430a884700e24c2430c930d2c1a22cc8e18d7b2621225e30e9293252e187494586190c2a4a44082929523864a642a89675112d470e009967aa0df004c00786212386190422095890c120ed4360906ea3873d2cb3586210c3a12a430a8013108e01c498486190c724c3430486c1262235ec459960c9e9718a4af191c301b24a047a586150026041430e861929da57a4a5f863d128658acb1e890f2cfb15545304f4b8ce218747a555e38c52470c423861d2bc559ee31d8942a99f533c52d56398f0258e4ace56798f021bbaa30c2bb09b6548401881cb28c1220e2548027001e22d44418c431d4614f426683f707660fec1db8398a503183c9404f2b83963caab3bc02d030a058a9f1c61527c559d68228912ace718f424a5589801e56247bb56718c32594e3079322ac77183c8bf508d8c1e4c1a845c60f0c324f9279ec1cb0345036606c8f098c3a10e6307931281b3594cb358625002642340018023003a0e5c1ca908b0bea59c431e84952c2e58ec79e8439087e0f4431e800f055e0364784856f0b1a391ab38c60f29af187483f508bacd6183c30e908aa903154ca408f7ca353183c30c861527f5423630786190c3a594cb3586250026423430486c50d7e422cb0b91a8a11b1854845863d263d422e3128847260d41fe30a931e81b30fdc06c841305f93cf60828f3d20fe422c84681cb094e535a93cc8b31af546a608280712c1a01c441288b30fb649e401891a8ac1b218c42581052c195856410943b2c293cf600784171e7959be1298228acdb1864307921cacd71874b34c60f251d599e200823119591c7e312871eaccb01d4abe52bd8c1e4af2b31c5510bed470e30791c2aca71874b2956618c1e4fcab2fc6192671039e00980e6acbb183c91d565b8b32130ab2cc7e12c35595e30792c6912f154462188af112e595603a83e4aca7183c91d96258c4a5892accc06f2b31594614c8098ac9f14cc261562582365892b26c2c90241397631f8e5ca4f301c42aa8d6502b2068a8dcd1b924f159160358031039659143eb564b846601c443e563b801e58eab24c5552a8f01ac01881cb2a8e1f5ab07d60f0e35591e40d892aab97008cae55281a502046c90f5645901a0592b21c2532c83072c01887eeac7f190c1fc556fa82608acae754b98bd6178c23c856f07e540b626d902d2a413da631f89428fd700c4ab746fba90607643f5892a8beb190ca5c45e7888219047bb83b50c1241bc2f385f50df53d2e1ed800f1e9653b408d8f691eed58f6922811b23b958ee83783b4a4f3485408d927887c7155c1f147838dda1bac3c184c2ac1b355c114471f8e3e1c6cb0683b49e97003c7a591cf1eee475ab1cc7632c6f0cdc3dd563585d64002832c64320c958b601595acac4b58941bc962d1f66171ca994f778c823ddab19c6431cb958c60e58c3cac5f10b4b10562d9f66589406883789f07003c7c1928b1eee4a4a423c5531fae13341da84231f3e54b4423562b80e258a240bc8a1102d58a63f088650452589e148824b2c4546e608e811f2371589616485050992083c315817eac470acca4552bf80ea4afab10c2530fe9587e17e85650976126221ec44d087a0bf2280c501089a0ed2b0ec5c301a95716ae28290ac37154c45a889d1f2a13341da8423285552662a9942b2932310a875c06521d544260339108ac3300b48475617801e2022abfc2332a2941f607880a4a0cb41942b3856120f9545601882532a29215e42b882e9fbf1d0c1c982af0522056c622444f8016113c12f95012046585cabf8fdeac2f002c227825f2a02408c7ef8053076158560d1815b0521551e41181a2a0cb0fe483283f687a313c41e883b29013219c22188092a8d3cbe4048f2e99f3041467c5613801e002c12f9501089e3f6406d560b87f2582c1fa56118466573ab07c71f2c1b0cf4a6d560b87ce)) (q (ReplayFast.packedGroup 6 0x17ac07f49fd862227f2b44c1ed03ce59444fe568783ee3eeaa9ec31b2a7a5a02b42cf5903295a0e0988014ad0307b40f394a313f954f618d809b2a7a17ac0e2555f83ce07acb288a98aa7b026c79f54e7837e54f40a354bb813a557a804c0f12011512619d85bd209a077a804c33b209a52d27b0d4e70e5d315e0878031289130a61c3960c980330a46078c012cfe315a40ec2cb0c4e0832403c5e103bd120e24194ba825f2074403812e9eb305a400a4f4f9e9e3fdc7ac84ad20a13d3e7b08f4f095640227b0c4a709523d82b3fc1f72c0959e62cc81c0ab6756cc45756758b321312b28c31129455126a24904098bb31740cf564f897652e2612c2e31849592e0f581e915122a2c3a28a8c9e830b7c7a054d3a9a6573ab1ec1170fb558ce3c0863b2b3a1d942dd858d0ad958ae42588632b9e07f4147562989565942ab0c25d2ac1587e164820e9f57050c0a38599038930962978faa952b2a546124f3d80d6043c79e560dac1a5856b0a85530aaa4e5ab0ad3a30aae4e32b06d2b3254e1544952560598aa4a6494685512515315662a85570aaa4c12a0ec455283a171ca99948a953f2a7c92155f18b1e0f9c2b84835816220d21bec37d07dd5766286850b0a560ec2aebc0d32b7f576406b55ab89061aeaab8c59f038921be437892aaabf16740e2554990b624aaa5dc28901fd52e6361849ea9630ce413e82faa81b14dc39c4fe58d821bbc374853705d61cfa225c621089650321fbc5ff0bfa0fdc24f84a10b2a14a47f24fa18c7e3e82a4cc3c12a9152062c685290b6e0bf2a3dc47f0ccd515eacf8c7d07f14f9e29d82f10e7d4f962dc82fca7c701e488142b582260ad2750c88d116a3a829ecc6c92c3d3d5608a8f54906b0c9c41a4d6f8b5a35ba7bdc1151ef54f5e08b9480a7ab0454b254e3380de38ca552c1151549143e3e2850e86df1f141b74d938f7e364a8ecc3832c65470e8ec95be920b190c4824f2d8d923cb2228c7c108a1096e313825a9e2b189cab843d18c4a0f4242cc0232bad07be23181ee8877190421d44c98c4a13220aec5391e29055e0ab811910b1055e8e1815d0c52211c0ab80292119470e0ae838102ae026400a807923854d461c0941aa59301e47bb51c38052008c8d2c60f223540b600e80290beb183c85a43f3870617d20aec15700521a9a0abc3f302ba18a44238156889f18a422741578c1e055a441c6c11fbd055e441815702324f9c81684a727ca1b049f18fdf8c76153a441c1570c1e220a0abc60f02ae4f8c31483810c76125484541578c1e0abc24383930c52053408c93e900e215548e18157233e140412d81df1fbe311443181590fb5220e9f3888327d146762f0856ca0f30c3c179415d82ba0fcc83c47158f021d8a0aec55300e604640ae87150faa58543eb415d8aa601cc08c919d0346208442f88af052205747ca519d82b252c21f9c119234a46741f9806b0062225c2f343f3890e02640a683f30c3a58ea1f9c62907063bf403d84431e5e190c31e90550a5652e428585df0b6e506c21083f2a33b469408c860f27b2136c15d964501323da48ce51a58706189c8d291c30c2a186430785f5280a57449ff51a581323da431383830c2a186430791a52ce6469a95fc07b04be1124b0280daa5731104a5741578aaa3afc0ab95aaa3870464b24506f870200527bdc0731d51202603d88089ed30e0c7dc4f2f88860ed277ec07b1e5d3a8e3c094ba8133183c04c945691bb1f4c46e83a299631874b2e4099813251821cbc6430d8232c204cc397095241bc30e8f7b0c1e4be4038809909ae3a8c459960d0c464c1cb1493208133026430e860f20de0e5c2548f7b25f2009c0828f69260e17f477e949907423f5a7bdc61d072e12a40918099020a003c243864328f6185430c860f1ed2135c75188b511662194038960d051e17fc149931f19624c8a7b4c0132aca4c926cbc4d70526365c75148df8c3a1a9a445c4271ad90e5e30e83971ed11c8e3609678872f1c8c1cb91c28e471c8c46f860f072e222c96488632a41237e0828723072e026430a82b511be190c31d92be91bf004cab2472391be0e5e082885901320e5c31d906f0c2a4ae21cbc10510b21c8a15ac397006a136415a9474835300d40d44723813241bc08286150c32183c7bd955f09464f6426d93d727aa4d4436082bb0f021c8aaafd06f0c32183c7bd9351020a40b49ec4f7b80263dea391c6ef0dd20a4c391828d0c9e1bfaa66d4ff031504be0f481eb025d515e30e928e84b70b1c12d8210a573183c9ea50798c1e4f12820c1e703d6057a7bdc1ab27ad0266307861d01324a3a787c551084e4102445c88b116641e41c68f7a91bf41bc30792b88133026430e8f4a9163135c99d485990b20e5e1cb839128ad21660388f0f056b0e3444a41a980e622c4af84099820a51ec04c82b50c1e557c30c86150c3a12a40d446978c821a5a15ac0710aaa0414243814d09b200d40908d65024622bc45a882128262424ad394cd03425064ae78749005209941838859105e214430a82388133041430e82b51ed212a404c829911bd574631e81aaa88f135c48942b5856a51ea46fc61503510ad60388555020a121c0a684d9006a0484a0794472b56048c45782b5056e008c410941312120684a0c95cf0e92099446f54cd8046574242bc857036951ee30e906f0d4f) (ReplayFast.packedGroup 6 0x7a4069813103da27140df8481041203fc1b694a314f908260f481eb03da034c4e281bf00a625040f38a7102e604c400a806106760acc04980792ab607845408a8d0b7a171c5448a8307ba3e341048fdd022a3aa2104c24b0cf240ec103c623041906fe0f581e901a625040f38a7102e604c40bb8a87002a07b44e28a7f00ba0a1453e8c350bc616f42e380ff15122a0c1d7809300f20e7454083dd202d04c60f481eb01a607b44e281e714e2250405f904d03d207ac06981ed138a079c538813114ea29f419d80f503ca06fc17d8313202a03c4165880703be0abc2e486c51f6d06fe0f481eb01a62fe453e413183d207ac0f680d3138a03c4098836b040d04c60f481eb01a6079c538833b03da271407a81e505f60c3c18e80f10596189c12181df03d207ac0f38a7103da27140638a83018a29dc2de85c929aa2a34b2594210cf241d2069c1eb01a60cec1118131037e003c0b981df296a177c2e381c506360c441608209158d0b0602b820301ad082611180d3037e0cec0b981df0bbe07141b588070596189c2e38013001e51242e48311063e0db42f194b502620314a1086bb0ece07ac56c8b0916062c3c5858b110cee1d1483a41bf8446034c19d81e5037e0b7c18b82fb041203d40f085df03890826b28813103d607b44e841bf841206fc188813101a607ac0f682c113a108260df831106da04c411180d3067607ac0f68208858302fc498420993a203fc2f181e0837f04c41118fab037d081e1b9823e8263034c11182c1067605b409881ed1fb252d40ef85df0b7a17240e081c5027604f418d8311063e126c3b382071ed2032c1018015126624fc49b967f1269081e069833b05c605b411181df0bbe0714188831f06360db42e385c90bc652d4160881d01ae01ec1048207125a201c33794210d7524b60f68a1a900f27dc7e282311e490b060b682e30676013ca5a8277818a2072111c0d30676088c0b6827701e252d213bc0d3044605b419d81df01a6088c098816d05c60cec0f281ed0bc216f42e385c31f1e04ec09e81b7296a126c17d941b286a24ecabb893d127e24dc13b848912665a1c49a413182da0cec0988807149d088e069833b03d607b411180f100ee24b402b801502e6077c2e382032869088e069833b03ca088c04d808f01f2027416082fb063e07842de85c71d0e40240f58605129625444a28953129a19b432c83dd206d0b06069833b058252d2498c9470029088e0f581ed2ca227420fdc47d083907e61c38ff681a707b40f381f903f62584111893112c603c406989f9049609dc18d896492c707ec4b0822312620b8c0f381bf03820c6c2f489632d0924c60f3813112d224c418d8281013608fa111c96103f207ac0f681e7138e2a4404d80f5044525860fd81f903d607b40f3896101e2271c069893105c605a40988203288925860fd81f92abe25840e08131027a24c407b89671ed20822498c1ed03ce24c24b0d55f03f616642ce89fd026206ec4b3896093fb16742cc85e92abe0b8c0fd81ed03ce06540b48967126324c400a496783ce01444fe896713f60e1c4b6801493f725bc00a496792d600520fdc1f903d607940f681e7001e01dc0fd89c701ea2a641888f4129cd07ee0fd81f900f601dc0f382e312ce03d407b805106fe082461e89fb0382166462089fd070e30ea4fdc1fb03f2259c06082e301ea0dfc03b807b01ee0144104804f018608ac007818d027604f44fb881d06c20cf462881c50b3e1d9c4fd49fd9e3e08c47d649fb83ce083482a85fd0bfe19b424f90592006407c1dd8c0093ef08cc11a8f1c92cf079c0f681f903f601dc4fe89618bb217541ab835303da079c0df81c5024604ec09e859d0b3e27ec5018a01140a196436b8f31122e21a445c82a5096a07dc1c389f700aa27fa0fdc1ed03ce07ec4fc831b2d0107ee0fc807701ea07ec111c31b047d07ee0fc80f503d6079c54882e306fe07ea104c59d083907ee0f38c0c83f3079c159955f2a7a5a2402780510412063409d813d0446018404781f9181e30540fd8c11070e3c7c79a8f6d1f0a3eb40108c5683f711f4a5d836d01fd07e60f3896104623c647888f1703f62fec0fc8c5683f707ec62b496183d2079c7c08f331ece00c408794e32081088ea9e955f2d12013c104813b027a04c40c6805103ce0acc4b4822312de25844b5896703ee3e047998f671f5a01c41c78c568447557cb418209aabe5a24028804f2a7a0b8c0f3968b00fe023c07c809d06fe08241118361038617a40ca8169092d25a64b18014892f25a400a422384960b8c1bf85db06b607940f382b305f60c7c18b8497044625a461e8c3b17fe312c5498c26892f0b8c0f38963002a05a440e4209ad125a2c07c808f2abe54f417181e712ca0d8418f8317092e258c605801504c205a409a8c152d1a08247a74497ad125a2caaf808f01f225940de831f06c20b8c1bf8051009e079c24b8c1a92cb0b8c0f281e703860bec2f48339032a25947ac4a93802a07dc54981691f023ccc7b3838b18ad125e1718261092e14d40ca8169002a0e1426144979e261d4c0f3968d04123d3c630896f180a00540b4964d092e07dc61544979f7641c47e7420984123c4c17183851d0a005424b81690cca0b2c30486930e355a36378866502d2005430386ee9d0b126c24c86c71d095a2e0df81c106da))) (q (q (ReplayFast.packedGroup 6 0x24ee1af87bd036524de1188233221924d62d184890a2a579446649338a3621ea498d605125f1874b0644f18be2232c34c84f108b124b6080892d018e0324605492d98260314679492180225282482c00f076a17fc24e48ff823606340bd48ed843a087c17d41c38b3e0c7c0e148e58c862022463c11900de10a4a38427b88e611fc5ca40d384f6034a453c27b2961224e13d945687ef09ec1fb487584f6520242dc27b1e8107be13d81ee909f09ec9ec443d84f610f2421c27b20c9210613d8904882309ec208483f84f64b2241cc27b1eed08f613d823c901b09ecad4480784f621d213fc27b04fd024613d80908fef09ec54b456584f61592396c27b18f90bf613d82fc85f709ec17d47178f7e0ca443b46a380661a8c77f46af89ae2482356c27b0c4a163426184fb2b464f941da468f8c765592339c6250e3518de32194650ad2003c1fc45d98d9212622e7c427145d156e27d87de850b213c077427b84f60a12284c55704ed115626c94c688a71f6ca0b44378c72523a20ac031039654721f7c23115490fae301866c87c3409cad7408b81161f6a1e6c82514b50e7e0938b14871f2df453a812b170d0dde21383e086a753dc14742e3885a094c1f742c187f632b2112c37704490a167d786111ff909ee30e860f1f8109de087954684af1b147d042238226592210dc04713b10866459942f020a418424742098b3e071a103c533284507be09a8211067e0bea0b8c53502fd057e03d80da826b083c13c82108267087412b820c82631d0407ac6bb068e1af2069c5290b2e0bf2068c33b02fa065a065c13d1b35030e06192b52c2e4f0a061c0c327a6155c95b40c38aa6154495d40b98262030c0b6833b01720b8c065804f04ed032e09880c302da0b8c0f681e901a60cec05c80f50196005409a8105056627bc0999445103a047412580d11fb2077c4f687df13e216f44f9848920363dcc7c883a1208201c41f5880a826704c4061816d067602e406582032b7d032e09880c302da0cec05c80ad05c6034c2ed835b0696173c0f481ed0196033405f89e5103a27b47ec81df13e201542e489eb13ea0e7433c843704aa216c45540f58c0224bc02780c50419030e05c813105c6034c0f481ed03ce00dc4f0895716aa013c07880f501ee030c19c955701822d6400a816920460b2c0f481e7169604cc35d8b6082671bcc0f481e702d20b8c09a8b5b0bb20d6c1ab863502660864472883f1e4623fc339872d16ce1c345b140c383d2034c0f3813103da27840278b4b017203dc07a8b55015a176c2e7803702be2d840f788a701860b8c14281710d762d745ac867103cb0e7421b40c383de245c0f381e901a600dc09880b916aa07b44f080f101ee013c5a5815f16c2255c17185db0bb217541ad835706a6173c1038b59018600540b4813516b607941e68099070e2d5c104811d209108263328f8f16c617a421086470cbe2d94367877e83cb0794449420781a607a40f3813103da278402780b901ee03d41038b5483df079c0f480d3006e04c405c8b5503da278407b804f1696057c5b080f503de081c5ac41ef907a07a40f3835b06ae08640b8c9570c6e05c2099c8b9111e20f40c881e903ce255c2ed85d90baa0d6c1ab821b079a1cb404c8b630cca048c099811d09662d4414b8fe082bf07a40f38b4f0bb617641ad83570c6a086431a8841107a21c447283cb03de3c8c1cd8b590ce219d45b3833d0b8a1ee47bc87bb0e2e0fca05cc13101a6176c1ad81e903da079c01b80b9041227845aa804f09062d2c5b0863502be2d642b9955705022d3c5a68223107a239479186af04a608d4788422386b60d5c10c415f8c6a07b40f381e913c20d6c1ab815f16ce0cf411181ef1e462d3c338827b04c1088e47681e5908608620afc6350bb617641ad83570ce61ab447588ed10e2210ca7883cc817304c405c815f067605b42e381e282bf02e409880d303d207b40f389e112ae2d5402780fb01f22d2c0af86350c6e2d840b8cb630d761a1c29d8683289d057e0f480d303ce04c40f689e1009e03ec5aa815f017200dc0b841bf80f200520b8c1e903ce2d2c4ab82e30bb617642ea835b06ae173c10c8839108220f4463887111ca0f341e5839b073e05c422a845907b601e42dc801516be04140b481350132156c5ad8071071e3d920b8c1e903ce2d2c3388f2316c21a3c343820c82bf02e409882e301a6176c2ec835b06ae07a40f281ed03ce00dc0af804f01f606fc5aa8b4b16ba0a140b8852f0b7e0bf410c884110e20f2c1cd845308b214242ae8641082a1ae205cc13101a606fc5aa80b903d2079c069813103da057c0df8b5916ba05c40278b4b01f203ec171835b06ae0d2c2e78037050a081c10c833904460982142c63716c61c3c80042238ce20ce441c883d29ba23947918b610d1a2d9ca1e9482840f07a40f38b4b169e083431186bb16c219dc31a905c82bf27840bb89f0817313343ef813101a607a40f3820916aa2d641ce8f3b026207b406981e703d22784027820712ae0acc05c80311ede05a400a8f8b1fb601e47bd9016817304c40f680d303ce07a44f0804f040e01b415980b90fee2034411815f031a3d4c7c581090339057e0f581e71ede057c0878f8a840f092c12982072049082609881bf867605b4a5a413181a607ac0f481e714e20cec09894b503d6) (ReplayFast.packedGroup 6 0x178c188831f1cfe0c6c69280511c9a19642c3866f0f820c5c6dc82ff06da1dfc3be88c90d9a39f43a78caf04d607dc7e28aa50a32395c22f88cf10a208e403f80890206292a28cc5e10bc6177c39685fb1d02085e3a28e7481d3168473f85870f8253940748e750b7a16e46238e5703ce117c43d40e99cfe1f042c3891b01d23a0448894dd29ca17842d08d250cb214f43b3874520da21ec22f8e570b8e311c197879f0de61be437a8e0f2a8639f2074c5e10b42178c2ef872d0b92032e72b8c4708be57f2028c311063e39fc3e0831b1a4a0c5c6dc836b05fe167423c8ac7140a16842f0881f1cea15f406580e91cc614645188813042e39b424485590e8a3a0439685c91cae311c0f3887b140611946578a4b05aa3f1c01b8051128e2c2a2acc57d08f216743bd8559122e24641ed88b910a212cc091812b03822c2c20d807f013a18ac3238a4b195e09b40fb8238842f032c0748311063e39fc502881f1cea15f42f08ac70f820c6c69283171b720dac17f85c30b82311c74081e7065e1d14501877b195e085c48e451981960c4418f8e7f140a207c73a857d0bc21684563836b05fe2a4473685c30b82311c740832f0e8a1c443bd421785aa09ac75c40cb940a1674188836b1cfa085c28f85190a4e398c7368b0b019613e409e9426842f0c4473e8311042e398c18f8e7f140a207c73a857d0bc22b1c23c859d05fe52941e980370d5a2c2c395891714ee1dfa395c311062e36e416c85e106d60d840c888150e5606240c586f3029a048c26184f5059639b437b8e0e842f0c4418b8db905b20c7c73f8a05103e39d42f08ac708f20c6c692836b05fe28c4409883b1122293c5858a83122e21a446b81230c560664657803704d6085a541c311063e39fc2be83171b720bfc7988a778ef6191c5414a4f8256313c0c5489185b20dac1b681f7195e088402a8b0b02562242518c57d0bc216842ce87c129ca3cc43bd86470e8a3a0439685c91cae311c53b8420940b2b1c23c859d06360c44692831f1cfe0c5c6dc82ff05fa144c29c85370a6214ac5858e7d1cc639b416b812b0b06136c46b81f7195e2244a7288b70ef612cc3a18487091223e62b78e7491230dac1b688131ad5136e43584cf10321fa447c81870966136c5b6481f8622201c7368a91158e0c7c73f87c10636349418b8db906d60bfc2d085e10b7616f42dc8e81188e395c0f3832f103e398c2c188911cfa280c65782d504d607dc6c187e508ca133c52582a51f8e01440958b0a94071d3c39f86bf0ddd22465488311063e39fc3e0831b1a4a0c5c6dc82ff05b21bd47f189011206235475c846504d6292c65780531f8d207e18f8317063603a45028a31149d03a6298881f01d2201c501481f8b3a11e429882fd0b422b1c188831f1cfe0bfc527841b084239d41ed81b70986121c54185598afa1dec448855881d30c6c1888d25063e16741b5853108f20bf440f809d149609b40db84c3062e01fc73a8ac71cfe36e417f836d06c2191c3348a710bfa18e448c87e710a208e40fb8caf04420f4c39f855b006e14042e380e904c2311c0578d68903f11e4210881f0c7a19a2563c4790b3a0c4418f8e7f062e36e41b586cd0da21b5c73e8e630a661cf450282fd0996130409b86c709ee1282552c311195e00dc18d8d25063e39fc18b8db905fe0fec33781f508ba117c72b8aa50da21b5c73e8e630a66166439685fb0ece3a0473a8745265d2a962c3826b05aa1dfc48b8a97907a085a0fac311062e36e417f831b1a4a393418f8e7f0cb20a1458582d7006e161c337836b152e292c0298caf04d607dc0fa86cd0efe245c48c886910a20a9411c8123025601fcb3c8e6283eb4cac36886d71cfa07d47314a978cb2161c136808901de1ff4a72803d0efe232411c86cd1cfa2a4e0fb874f195d0a1601b805500a232bc525826b03ee11a41424a9186360c44692831f1cfe0c5c6dc836b05fe144c2eb85150a2e146c7318e3f161604f40cc819500aa014401b8caf149609ac0fb8a911c9a1964142c08905092a4628a8e630a362c2c09e85990a2e38fc28984cd133a11e426184cb05fa1b0c08f80150942025c2b1881e95070c443a28e81063634942ce857d0f82178c2d085e10b8217242e28e6d188e395c5418a770a2a145c28d8e631c7e2c2c35683d29507178c2ce842094ef079c03f809d149609b405884651d8129c62be877e94070c7c18d836d1402280c52746ad863e0c5c1b5813d032a130c26586c3106e1bac356873e949f167423c82fd083610842b181b7098528162ce847905fa132c26081b70ac61072501c47907a60ed4a579052940311c42fd49fd861a0ccc17d49f9822a04248e549f7803a008c84148ef91de54824fac74b04521e5c125942093e718847a649f18afa07ac09586d7126925864b092dc93db42bcaaa90ac93cb279485e90bf077643124f2d4fd07820f1c99e45f58bea42b24f0c8a112312746183830319f9271e0fb891492d3335c2c08cc492cf08c401087dd203925962448ff90129034606881e092c71d841a184ff03bd258630c92ce92af56e49739319095a47424a9d3930aa64aba4a8d1c7052a4a824a6c84b104a06824a5c94b052a0a7c9b9494ba43a0a5c8f249478256062a4a2c2d911921b447b0494192820a549bb4941a3ce0a5c910493f86ca08fa49ec119051d)) (q (ReplayFast.packedGroup 6 0x18bc39740cb88e20f9c20e40af8b3a16842e580811cae11c417e85330a52059c73e8e6d122e23242d18647015e39d2040c5a10b5616cc2d28e6d188e39d40e08d8f048d00e6188831b1a4a025c0448e4d0b3a014471f846d04da07b418f8e7f0f820c5c6dc82ff06c2160c0ee8b0b032a048c07580391e62246c46a85a10102063c29781df010739b42d78c46810316841b5836101d20bf4056847101da395c01b85ab0b66526c736816f188d00e617f8311063e39fc0f680511c7e11b418d8d25012e0224726859d062e36e436b81dd1616065409180cb01d6160c041808100fe09b43e083610c8e08dc15288d705460b3c73e853b03ea1dec48b891b1172235425980e9023202b414880ed10c600e43ed41f58b3a11b40f6874307da21ec45b84b302320a44210886303ea1f6c01c80ec87db16742d083ed05fa11c472b40cb8b061f0443588690fd2235448b80cb0965077636b82d7008604ac0c5881329ca133c798823705490656188831b1a4a025c0448e4d0b3a01fc0e040af88e2077204bc31100a238fc18d8d2504da07b418f8e7f0f820c5c6dc80af0ffa200ca7284c9032a025c73186551e61137e095828487db16842d585b30b6216947368c471d0239d44b1856e832b0dac17f85130a2e14947368b0b032a3c4c0b78e0f188e0b3c193835e857b054c0c44167902a064429a85330a522c2c73e8e6d00861b445b682d709be062204bc599099202bc3ff88150ffa00f4a7287e70622014471f846d0636349413681ed063e39fc3e083171b720bfc1b081c102ce0af446785a10a721964726809702da0fb429182fc8a731dfc14f82388a47168420884711cae16ac2d284859cda091c73a42bd8b3213240e080af0ffe20543fd88bf10060c440288e3f0636349413681ed063e39fc3e083171b720bfc1b085cb0afa161c73a8e4d012e05b41af83ed1402395cb2d8487092239b41ce82bc833300dc021819916150af61b5836109c6139437982bd029a0b2c70743ed8bc214d42948b0b1cda010c0c48153029a077c623416d933a0b3c16b82d91c1e2c2c73e8f590cc9059e2cc84c9038202bc3f388030622014471f846d0636349413681ed063e39fc3e0899d062e36e41b582ff050a2c2c29a819502ce0d7c1678e0f02da3c4c0b48c471cda00542d78097119e093e2c38e4c82cf02bc3f3831100a238fc23681ed063e39fc3e081670b42233c2be8e750b7616f4740832f188d059e18883171b72014471f831b1a4a09b41428b0b099214d42cc81c1063e39fc4ce82fd02ce15f42c38e751c9a025c20883ec82cf0dac18883171b72014471f831b1a4a09b41428b0b099206640ca81c1015e1ff444f94e50fce11b40f680dd063e39fc3e082ff06c2233c0b38e4d0cde404424286590816108c8e2916b0efa093c60c4167933a025c23880e901aa059c00a428588da0a12264c0af0622014471f846d06363494136831f1cfe0c5c6dc82ff024606ec0758e63027a2c2c292828585ae1f22075c7fd116e53943f3846d03da1f0428e85830dae12cc46780cb8ef6121c2d087430a9223e2057c31100a238fc236831b1a4a09b418f8e7f01de010c58580af036e04f43568e6301963932057c311062e36e418f8e7f050a39f416c80511c7e148c236831b1a4a09b40778043161600dc07580ad06d60bfc1b08199296e17c42f085351cc6160c29c80ad1c7e11b405880af1b06395c6b48e8111961a6426484588d5b167418883171b720c7c73f82851cfa1b4416c80511c7e148c236831b1a4a09b40778043161603ac0f687c106c2048c0db813d1cc61bc42c181f50d5a168446a887b120222dc39783c709691ab688780ad05fa07840c78c47039643fa0fac0ad03e90a1618880511c7e11b418d8d2504da03bc0218b0b006e03ac05681ed063e39fc3e083171b720d8429d8fcd036e06ec09e8e630a3a160c0658e4d01d2235448d8f310c8e10840fac5e308e2078472b80b1188d03a62d082fd03c211c462385b31cad032e1fd8659070e19bc89f405186360c44692831f1cfe0c5c6dc836b05fe0d840288e4d0b0e196406585d703ea03a42f184730902395c525826d01120a1473e86ad0ffa156407546ada9ca00f43bf82390d9a2a4a2acc0ad016214e60f08c4689b70dacae942858a26147c2938e63161604f40cc40e98622032c5488e6d00a2175c0fa8513063e39fc18d8d251c9a1964337836d037a16fc2db85c11cae39d4740876707ba1d149f68e87020645940448a4a81970c4418f8e7f063634940288e4d0cb2161c18b8db905fe032c0748e5708e6136c17e81bd0b3200dc1428e6316163cc416b812b2bde245a26dc2ff0a7214dc298852b161639f47318e6d05ae04ac36888c909b6539444882a4837b0c4418f8e7f0636349472686590cde0c5c6dc836b06da0bf40de81bb0b32040c0cc8e6314962c2c044812b21e903a60658311063e39fc18d8d2500a2393432c85870f820c5c6dc836b05fe117c0fa80e90ab23cc43bf88c91cc61b3473e85310e8117ee09e8b0a8ab3117c48c891b0fce23542d585b30b6216947368c471d0239d4295859305fa556c24080ad149609b404480ea81d30c441b5836d03da07ac5258b0b0902040c29c81b70331032e188831f1cfe01447268587063619bc3e085a10ab2246c0748e6d0b7e170c06545598b42) (q (ReplayFast.packedGroup 6 0x160c36b8375122d014602892fb046a4452028c2330462452a01cc2d7128d002618f831706360c446dc8e7f1a4a014471f80391496002473180810106191c32c8e4d0b3a11f4210408386220c5c6dc831f1cfe0c6c69280511c7e00e452580091cc602042c1851d0f82267417f836d06c23cc448b891b123a539441e80830b3a11f47e380ff011e025c72b846111aa16842d98c47038202fc65281de812f555c0638d69188e0cac1328eb903e20b54585804f195d023e01b81eb06ae0d6c585804f2baa32ba041ce7f1cc63cc448c88a1122e22e448d8d251c7e020436b85830a3a1f04726866f08ce0e1c20484b5095e048c041900311a9020e2a38e750b260702040c07f013a393432c88d113c23cc2004c3110072292c0288e3f0636349418f8e7f062e36e417f8599012e020c1ad82651ad2020404e81b71c9a19642338009188e023c2d085b30b5e16d472b8e6d1d0211dc06484f10e59023e2c387c111aa246c3bf88c90d9a39f429984ca80130c440288e3f0072292c040809d1c9a119c18f8e7f0636349432c8587010609946b4835b012e1f0417f83610012031446a81e12ab6246c2de8e81042e1df2040c3110636349404182651ad20d541ad80970b3200e452580511c7e0c7c73f87c106da0d8405795571616395c2308081011e311c06280ff01fa11f407b8e4d102a412a047c3610622166401c8a4b0636349404182651ad2555c72b808100a238fc230835b012e0c7c73f87c1133a0c5c6dc82ff06da023c7368529019603fc17e88750182170473a80151d0215f409b84930e8a2354262891b0d9a1dea065c2ff08fa063c726891b0b0e196436a877e811f0d8418885990072292c18d8d25010609946b495571cae02040288e3f08c202bc585835506920d6c04b831f1cfe1f0418b8db906d60bfc1b68153073a03a448d808f0be211f472685870cb221e43bf88c9117e1b3473e84e90de61cf2047c15301fe040c056803703b253d415e40838b320c4401c8a4b06da0d8404785a10196020472b84770ae60bf406385290105032e04785cd0b960c4401c8a4b0636349418f8e7f062e0bfc03f809d036e3934337865902ce228c20583db0012311c2d785a9090900261888039149602742d0831b06c2078400480f3018e06f472b85290b5639b2047c09709460c4401c8a4b00a238fc18f8e7f0f820c6c69283171b72069417f80cb00fe023c04e81b702da393433785870cb2119c075816711462354205840d1eba3e6c039838b021204bc0ce41679c9a19642c38db91236214c3bf82390d9a2502075c6590b0e1f040f38d8311aa21ec0c9891b10a6227c195877d0a72102c03a91c50aae0dea065c0970b320c4401c8a4b00a238fc18d8d25063e39fc18b8db9015e2c2c0658c47032205ba065c36d062200e452583171b720c7c73f831b1a4a014471f8599012e02bc58580eb01fe0b5c0f587c1133a0bfc06380bf018a395c6b484610196206440a835f119a0c942be8e0f289239d2065c31100a238fc01c8a4b06da0c5c6dc831f1cfe0c6c6928599012e02bc58580eb020600dc16b80cb031503ae16b81eb0f820bfc1b6836108ba11f40c781671c9a246c0b78587188e177440d80f701fa03146b48325065a383c0758e8081ef178c01b80f7031205340f1416f9236079c3e082ff06da0b5c1af832f064e0cac7408e0f1ad2555c72b846101d6040c01b816e81d70dac17f85e30be211f472685870cb203ac3bf8e7d0d9a1c3439e416f88c2079c25187c105fe0db407f816f015a39b415e8153073a204440a9479106622fc466843503ae13942c393d68323079c04b8599062200e452580511c7e0c7c73f83171b720bfc1b68819031e040c01b80af16160b5c15e816f1cd902be2cc80ae831f1f0422e847d049e23520b7c52905fa21d42df85c11cea395c740857d08c2360a0b3c7c108ba11f4127819281d320640c380cb8246070204bc599062200e452580511c7e26741b585170a4a39b4585813d02d6005404781c080730c440288e3f0636349404b807f011239342ce80390a3a14947318b0b015f04f40e0403986220c6c6928097011239342ce807f00a238fc236826d03da0c7c73f87c1062e36e41b582ff06c200e473180af02ce032c2f080e90afa2354467891b0fce03b40b78e570b8e14642e28c470ef63a046c986cd0da21bcc39e8e7c82df15f42f180b1188e172474087451f7a1df2074c5e11c9a11b473a85b7140216f47368e57188e0e7405880ed0ffe223c0c740cb86d60c440288e3f0072398c0b38361062e36e418f8e7f012e01fc18d8d2501123934057859d04da032c0b78e571cfa1b442ac80e882cf010c0b38535161503a616c846d01da1ffc0c880e882df0d84188831b063e0c5c6dc80511c7e025c03f8d25011239342ce80391cc639fc05780cb1cae09b42ac846d06d614cc0b380ed0ffe223c0b78e6d073a063e1e5860f079105be1b0831105fe0c6c18f83171b72014471f809700fe34940448e4d0b3a00e47318e7f015e032c72b826d0ab211b41b5853302ce03b440181ed0f82136c74090010e1e383c167832906bd059e02185fb033103ae3e088d51236240417f836105b21b447f181930ef61bcc3cd87430f6e3a02065c46d03da39fc3e0847105fa14d42998b0b1cfa0b5c36880cb1cea15f446a890101d3) (ReplayFast.packedGroup 6 0x7ce05580eb0de60be4178835b0e1e0f745238db11ca62edc0f98caa8e1f059c046808913d10d6e1ad870f065a359a387d485124651fc5de8db71cc22924096903886b7297c5ee8ddf199e3b1c0f9c08903e50bc669186f30b4e0bc43878a1b1a3a343c67680b306520d6a178c5a70f7e348450d8cfd1702347c28a846913a2021c09680e28417182c9834209815603ac105870f1d0a0bc417c820885e333245ed87511bb10826a7d820905e23432104cdbf02ce08241ee8bf31dca07cc673475194ba34f475886d985aa07dc09685db810a2452178ca27171a35546a88d4b1a8207b4234812d09120f74817893484132f847678cd503e704b416a89c682cf454c1199116812b025439f873b0bd21b64304865b0d7a1adc1b6863f105502561b9836b059a0bc417582ef05ca1af435d86470cb6197c33086710c121b64a0687390bd2144c29685330f2207cc3a1874d0d921d44104809502ce36fc2ed8cc919ce337465f8ce5158220d62338387025625922edc1f71cd2390c73d8e731ca212241c392e682cf07ac5884095906a059c2ed8095109a1be47f5907a909b07ac55a8afb15fa07dc2448fba812b0c042d687bf109a09ac6b78e0d1c0a382457a8467070e04ac04a484d8f7e21343d0892912563ae4132885b0af721d42bd858119b121d666385791985216e3df88d5036e119c6609057190121361948c9a8bb716b43df88510f4224a42ed884d192e323c2bd846711a9176e0f585d50bb62b8c5748aeb070e2102426c85115ca011c426485186523672426c5ad0f42249440a818902aa36720b3c167109a36d20b3c7bf194633144b48abf19be0ca423381eb02cd2136180826b1c161efc1948e6b1c922c1c2d3857b08ce07ac0c948439fa24b3a41ace3b1b5a329c180826b03ee210c41a8e15107a2c52421ce17163220f60f58d6e906b122498d86f91c050826694820901d620d468c80fd03d234843df85ad1a36119c42188cd159a31dc40a80470315082668c87bf04122b3c6a18c791a72353468281eb008e160423385a719d600e2104c7bf0b5a346c2338209024620f4421c4670f7e0e1c2c08841158a345c0f58094908316b43df83290df2403c5544209841201fc2d687bf08ce20ec41ecd13159a351419486f903d615ec554483b88ce3d3c46885812bed20d65bf8b851706052c5c680eb17122e1c19484671e9e1efc2d686f9155120ae3c887930db21c4a32ec59b0cba1e4a3abc7572ab1207e17586e305551bb607e86ec8eab1d5474448138f1a1ba46b186f08e2b1b0431d8714901f0fc443a83b48fff044c78747fb80f621023f4c641257d0196032946c8fcf003c051903301511bb63768fcd071d06c629081b08f9306340bc479f80e61e7a3d8c59505f91e7e08b81e903ce154cad98f948f37135c245472b8a0a4ae2388cd3f02ca203c47a46fb8f620b1c38e46d58c52144410682b304963dea335c2c911ed11f605581c30cd9040678d810108fa19aa35ac027003a183c84f46ad8d5a009c011801d21011ab63569097002e43c2356c01f0032421234ed26f0c1649b234cc109021e46da32cc07500e2442232ac5f1154d1926083884c8b7b16f4a99462f839213340c045fb8c4a13ec2ebc4a10ba312741da95a30b721634ab682fc8b9709ac180835e8aff0b440aa81868367066c0d9457383d624ca2acc079108515261a082608a8f0c3442d45398b56146c0f58461073a139643c88bf09c914d629b873c86e3187c1b8452f80da59ba291c4291dfd13be47e8d7d2a4112e625c84ee8a33308477f45118c52083a278c7a50c7e2e54aa786b52a1d136e4608924899f045408c860f254d13262ce8144898b15843ac82fd08fe541a249c6430d82153a02ec18d00ba015c24083d2890b1a7c18b950688bb0eec1e390d888b354fc0a24435a6fe4642206c3b52b461cb2205c569093d102608b8065002e1f5a1f6c8fd09c22224479960887d7044c32443d58bae1744ac043c9905606d217ac31305e90b8614382e105f50dee09485851f4a06ca1bac28701ea3fca1b8c7a50c7e1a7204bc461012d0d762da80b70cf21bea1add4832a9209521acc5f10a5a1d4c22c435586c20db413043498b72115a18bc3410f6d0af614a829925290a8e2d28834849f0d943db4247924220e211bc3850246131c11b92a7255e12ac4c78299253508de0918237070a131c12384ad131e0a649424247a52a08de1c28123098e085c11b92c5095225444c74237853e12b44c74217870a131c8e092a7255e07d614f84ab131d07c61c283832c0a266a0f2c46d0a4a010c16b812720090776aa0835906ba075e288818a827304e403a9438837b1b0c25f8f0a81cb0c2c07241b78b62066623088d4832b07a42c5837110fd06461439504831f14741c38aac82df0c7418c831319f904de299813682db00dc49641678b4e512a09bc6e10e8104be1ea844d2b21040e32f842081fb03dc56181291a0503de0968127159903ce49b9103046a4a42075c0eb01e62f4c2bc8bd681e715ec2c08be481d716142c4857f1d59032e0f384650162032a074c4890b462312065c5b31c6903261f586e8818b1654060c47905f902fe29d82f10e7902be05780bf157e056c55a40bf82a2054c65140af980e2a3c0aa8bfc812f16ac0f2408f873a055427440838e164002040cf310256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191c9f3837509aa0d9c39f87392a860dac16686cd0f160bf41ee8467036203840f381eb0baa2a3c55a8abd1582170c1c38841157d06c63df85d319ba32645608387025606c47f883c11ffd038623385a109aa03842c0818f04d6048c03f81c71eea04ac0968a7281c316840708cdd190a324c63b830104ca11a40c944d58a3a149455e44698b0215ec65085b71ade25a21eec5a101c2330c6478c81157233046398c9f199214740f5846104ca0c046b787bf032633142db857a87ab189c29b8f4706e61aec31083d287930a1c1bdc6230d750c96313836727ce2adc64681eb05ae0c94659865f2a1e553435b826306da0a0c63f86710d0a1a1c6388cbf196a0c043df832d10e653742cd87930b620d463a187a0864b189c9f38ab706ea32dc29081eb06ce160419286bd0d76566c33086850d120d421bac6e11ebd0d9e17586e30e750d466388cb5197e31fc6468ab70b62117c3df832d042b099416b8214864b0d941318373050609f4144828720021cfc7a38c7f18e232e42f085130a7632345048ab705ae0c040f6846905e232fc17bc6850f750bc63df832d0b5a064a070c0e106520c94644426b8b02147446788a111a1092604484de843714840f58a0714162854504812b0b02119c1c387bf1559085618081928413082410d8a52841301140208b1483e70d9417941b38c3a497a0b7d65325dd05b60079076815f18444a54095812a02bc362816d06da0dcc0b787410bd215343ca416f815e02543c08c1d0d6d05b60578095183a1aea057c0950de60d9c0f986030d7e1b1c38287030e0e1b9c10486470cbe198417886bb0ce202bc1b082ff06d60c4c18f87410bc2144c2998537029606cc0b6816f042a04b40958a86842b38ec10a8e48836b478c8f584a723bd05be7a7816f025a09240da8215870e477c8fe91f5052e56da0dac585036a34cc58f8e1b011a0f242bf41b59c0616141a68923124a51fc40a81b5042a023456442499ca238141a68925102a0854580416f976605bc5ed8a81175a04ac1a8416f8b02119c5e287bf0b5a2aa41948ba882db3d3c18f831305fe05bc135816d049237645798dab1b9e023410a881711a109ae6e98ba115da371c2c0808d02522344a4381b4836719c413581b31bcd09ae5dc86711cbe2c1409383750ce2049c1358eb106a23872135c12705ae162404681b5105a20545e0857f11a654040a681e3186d05b65d38b9d17361efc2d6885102d909262c287bf0b5a2144a418923124a51fc40a8249025208540da808d1b4109265748ae7011a20ea10ac1290afd06ce5758dd1173e36946f78dc503d6162419480f78f7e16b407b416d8b0203de2338aa8815f0bc435d86710412198432f86e706ce1bcc3c882490aee17a42cb859f1fe61d040a58363059a085405780f702da29d45618acf159a2b4407e837a82db07ac1358d51171234146a18d4d1a2a1efc194830301fa14842d394831552073449189251256117c511947f102a3ae40d988d904ce05b2135c51b05ee34345be8cfb069a03f413542f782960bdc5c38b8b071e0dee24482f485ef146c07e82f505ee0dd668983511a950d6eb23834c85ef0bdc2448d1685ef146c2bf881129ba0bdc1a68d2881ef31b463d8c6f18f22da45578c7701ee14541a8c34d04d7591c2bf40af8412197c33082490f2215dc2f485970b3e085416683630296177c379826b015e32645b58c951916324c7ba8ab30f7e0c1c04685ad0a2a05541a840af815e2de45bb8b7514e6122409582f5a3a2485c14b91e2815f0c043388647011a0bd409681b5105220b441794dd102a228446880af156a2afc560834d86521352057c521030e053405781e300160f4c65c857f19390bd60f48cd91942335c66e8abd0b4e0ca40aa851b0f7e049c1ea8aa884d7082432f866104921e442bb85970b3e0854166814b0ce2191c135834d0f7e0bd418081f706b607a4046823910a600f43de87e5036a0ca4096812715f50d6e0fb830104d619c44ab8baf150a20f45f142f58de60bd45d18ba1173e29e45cb85a70a2a122419481552906136c27342f58f7e0b341b186f303d20c1c04682f5036a0bdc4288ae51d7204a44958de90b4e520a17ac7bf059a0d8c3de835f05ea21421a6c14b069a37ec6f78df5174e2bcc6d585150912168c183808d025205547ad835187aa038a1a6c26b03ee0d345f98beb17e22a34244812b23a10d36180808d0472214c3de81b5025a049c59c42158296085475b8cc917b6376469e8ebd1d6207dc1ad4215859a19c410a834d07e2415c78a4215829634045c28d371a7631cc07b8d391a2207a418184891ade474410a9212869b052c1a6835106ea2e745ea8a81175a0c0441e437583d20c1c1ba8dd31b42374457487170a2a04a440a857e86eb0c1c0f487bf03ee0dd470f8eab1d660ca40968c5512750dd60f48d6f1c4238741adc12d091247421a8ccc5191e327c5b8830103d235ba1a6c14b06a209ac6628c8f193e331c6618b7115720554096851509120dec903855724350bc61b68373069907ce0f9854d04131af41b6878e83e70d9c04a86f30d9a1cc4370873301ea0dd4304836504c60db4141827d0512196c32e86b70bf2556433886810d2e1a0c10487bf03e60bc46788d01170a31cc69a832d03d20c0c16a8a9c85e303ac17c8daf1952391c5da86d91489) (ReplayFast.packedGroup 6 0x71e106827d06720252057c0af007a180439d82ef03870b9410741b18c02083a057c16d007a004c103853b0a5a17a400886050e621cd4a8f81c30e1a02bc330865f063e50443c8847d20ee1e94ad540af802605f42f4951f0bc2180405787910362083a057c38507060d843c3856b015d070e2f485e10c0e0e141c186010e3a070c3c8856b06c20c7c16480af83be07c40e380af1fd1071e11b9035042d070e1c285e90706178430386050ed906c62f085e9070a181c3028383050e1aec17d87a511ee0cc43b6418b8f7e2aa20b6c319103d040e222954e81df197c20d40e186560d7204ac6bd0f1a0bea01ec095007a0dea042c7bf0b62177201cc521007100f607083d50792189c1ba836727ce17fc1b2826306da0dcc141827d0512400439f873b00be17a42f085130d9a06c417b803d010a040c16a80ef15b62b2458f830103ee09ac43481c3054903be0b680ef041105b60e3816d031628720e3c2d51d2e35c4696830103ee2a5c135418b8072204440a94dd02da34bc6998cef0b5a1efc1968d79053634aa0b6c2d5060207dc10d410385ee37145738dc7146a373c2d687bf0386010416d85fd031620546bc8dad1b82197c35b841b08421d5c343807907f1021636680850412040c8058ae682070b540778ac913a629fc0fb812d0b0a176a077c2d5008204ac52c8a2b143a1efc196830103ee5312042c6cd010a274c51a8249143902160a580ef020637145738b9b05b60c1c04288e8820707dc8498103179204ac53f4103825a0e7a077c14b159233fc6998cef0dda2e0c3df832d0606073201ec62706ca0dcc39f85e105ee1cec36685130bd20f541e493e70512017c1b38283200203841ba85ff0bfa08540228103007a052c0f2865f0d661e04055829d01de1bb484b909f0776153c84c40ef811207dc04290b9216e42ec3cc8bda807b0bc408180e10c4e4f9c1b3837507aa0dcc80083c905060a2402f873f0bd21784289873b0d9a0854022846d06ca0bdc0d8836d04c605b414281c701de1ff4158803d064a0c040fb823913da191c31086b6864b2b3c5668ad50b021efc2d685dc838f11b403f8089038e2b3c5668ad502460e1c2c087bf0b5a2ab2142c35103860a120b6c2d5008a11b41b9873f0a2609f4141826327ce05b4192807f01de200c23484df1a6e35dc1ee8eb088d30b545928acb15ba0f7619685ca864b0dcc39f85e906da07120b6c7bf1e0a07dc69e410381c2189c9f3836706ea0f541b9900107920a2402f873f0bd21784289873b0d9a0854022846d06da098c2ff85fd02da040c1788ae905b60c941a8c07f03890c9680281c38246070a081c04505120a0c2ff85fd02060a7405582f18cbe0792081c07f020634040428b9c82db0114141828900be06c41fd816d01560a74044808716f90a7684490850776153c843416d808a11b4141836d04c605b40e381231e160a745758d0305b60224802429d88da0e1c2c090d7210a3c1c8698aad0112134c682416d87f6070c0b68146842b0d9417b8283051206c413e836d042a0b6c023829d0492290c51d8a29147a16b419682f1024604a40e189e685e31efc0c5818f102228dca6e829a853b288450c8a171446289c09580390f7e16b4196881129ba063c50f829b8cbe1adc3c9867106a1063e2338581031d09ae3df832d10ed092616d830103ee086ca668123024e070c4f7421b825653fc01c4215851209f4141836d04c60d944ed89cf13b2272c4e682d50602085433886850d66277c3c985ad065a1d0c0dc42158d6e1eec32f89df13aa1efc2d6832d08ce16040c941b183da07ac4e789cb13a607dc7df8f0307821d4c7da40e187aa0f24313837506ce4f9c19280e106e60a24800873f0e7617a42f081b103da07ac4e441b18d9a0a2413e828306da098c1b284d5036208541fd84670492079432386b30f76086c14d8c9918da1efc2d6808904d50a6e14d829c8437272410d85ad14290a6e044829a853b16042338c7b155e1efc2d6812b031d0a6e2c0846709be2344560889f0f7e16b443d424998f22afc64a824914210856131836d050609f414481b109aa085455f8cc5192a284432f958309bd0856144827d05060db4131836509aa079432f86b3191e320455c8c7314161eec16b812b060211b426f8cc90fda0bc403f8b7118a215ea0f2c6230d6d06e63df81b88363135455e8c85192631dc66b82d7060206c4661865f0d6e1e4c33886850d0e1d0c66e829d0f7e19f20d8ca0f008611b464982d718ee022480281e50246070c5ba40e18c4e4f9c1ba83c907aa0c9426a83670d7a1aecacd865f0cc219c434286890c4203842f485e10a5a06c410a8cc319ba2af46428c93199631dc66b84670f7e0cb42d6826505ae0e741808eb905e224ac455857b0f4210cc3a183db0ae108569f38375036213541b38215191e320455c8cc118e6332466282d70256099423083010f7e0cb41788d6f10ee161464f881516e20b94469831f18060cec17d421588ce160414d83dd19ca31e46438c95199a1efc19685b104290f762c0846707ba0e7463a8cd519063244180826505ae0bc21eec387059b4e0430892e2853b16ac2d68cd4853716041c3846715662aec5578ac115622afc2d8826506021efc196839d119a064c97188b905360a7425a41b183d62aec55e8ab9157e0e1c1ce8fee81c3)) (q (ReplayFast.packedGroup 6 0x40049f386c30bfe1c8c33186bb0c72071c2b783b32aa203dc18d81c50d7207dc0f840f7807a0a1c35e81c309461bbc35f82ef2002071c9f386630d7619c407b41f78442358411f40f78946052c323822101ee081a0f8c6390caa080c35240f7894602bc01b80b903e204b409480f715d907c625180af024e06b42d680ef2906249440a81f108ce2e740958a80838f0bbc0e1803d050e1af425186ef0d7e1cfc2f085e920024f9c36185ff0e46198c35d863903ee1edc345876106c205fc10a856b04360bbc39f85e90bc215ac9f38237038e071211bc4a3029608dc11c812b15122a046148a7e84732e745d18c291735086e25181a5029608dc0968129043508de8ff921923da46ec0ab91c884372ba45778c2915cd08562b783f083ef17842f482870d7a198c35d856f03ed081e8ff860f243d07e614386bb0d7a071c07f41f78ce2191c1108037046e07dc10d81f9042a081c12441f9847207e42d38f31123e520a11cc24903f637d411c8dce84932d0458f823989120e1c9d0421b846e07dc11c821b168a37ec0408e9c843707e47988911122e537440a94830072086a11cc237042a3bd20e1c2870d7a013c35d82ef0dce1cec30f86310e0e070a11bc5790b06160475d421b8b5a2cea0fcc21b15da2bbc573848903f203da10dc1eb042e173423394831b8e367c6e48925091205543ba42178f7e03bc55485a71be108561049483124a205410a81eb0072062c2338dcc842b2cfc0438b43163a12240fc80ee8413169c2d68eec840f38047528ef103d620d20fbc1f71bb22c940fd8ec283ef07dc6eb8eb51646388c1ad803883ef07dc6ea8b2103f700e4ae68f3083ef169c3a2948312462494a7288150efa3cc41a78dd315d236840aa818883eb079c0f58aa083e329fc01c8b9a83cb4a9495192b3254e45d4214966283870a1c35e86bb0386071ca808f3e81ef2ba457380f715e5071e809823c83870a1c0d8c059044106b65d08bd517de2a1c0408bca824f2f6c5468bd1174e2fdc040c387010103be2d6818a815f02bc07785830b0a2f62077c0af17a6162c75740af8b02161c2c48be8810f2c8c2338b1c809f0a1c35e86bb0ce20bbc01e86010706181c1c280ef0cc6013c37786e70e761d043a7816d0bd21784289852d015e15b40098147201a1bcc00981470c0e1bbc1c2864701d6021c0d68f4f024e26f44d389c3132626c44df89550f82119c4f841278026004409381b12906062c49194e503863cc44d28467135d070e4c58467131906c6191832f04fe125a0d6c013002226844d489b7137226d44fd84670e8a364a093c5a70b6a25ca043c33b0592077a027c04f05de14cc39f82870d7603bc01e858d04ae049c1c2838304fe021a0b6c70d0d1a0842093c6012031021e0f8892f1335013e17782870d7603bc35e85330e7e049c5dd86cd070a004c01e82fd0986048c0a18087009e0882043c6630c8e0bbc0b6830f132e021c4cf416d850e0bec12e816c810f24e44ac808708a105b63d786070c0250842df82c70e41049e300831b20320bea077c3850c0e0e041c182870d7a1aec31c82ef007a19b4110812702da1bbc2ca8533297a130c077841d027a027402c416d85de088430383830c021b9c39d87410e9e016437d85e903f60bec04e8320824f0bbc110803707f6181c1c1809505f60bfc18880ef0dde1b9c3a0874f00b217a40fd807f1ac2049c4a4898b12b606b44d041278026052430386ef070a0e041c1816d024e255c01281b103864e1c9cf9393232e00cc214810d0271070e1c2838109524f3c1dd93f0836312b40d84127931e257c093894e83630e1430692e903ea4e620b6c16d2cda186c8e6416d870247f490283bb243903be1c2801300220e0c2ca8533098610740a1804f0145030e4ad8451134902be30386010e3a1cea04ac601018500f601e8601012a0c4c05782ef050e0bec061c3311f9102be01e8095062606c430082e5114e083204ac03d0c0202bc0e381c3012a0bf43c5954d0419025601e838301de0e140578249042e071c10d816d012a4ba44bf898903ee25da04ac1c3015e071c01e838107a6081c02d82890d7a1e0411c873f2b561ebc04a8385049207941c180ef043605b4302860104120ce419d86a50b72030c4c3899112fa26b44c289b512e626fc133830105aa119c2c0851d1b05081e057803d070603bc1c28249042e07941c08207046e0acc1318611042a27b2131d0d525d24e649c79381003600bc08c9664847300f405781c70471070e01e80af038e18040e1874084931b842cb84c081df166c0774217815e071c01e860104721d0410b827d041908e617281b0842f02bc35e878b05fa1e043c686bb007a05b40f281c70436085c1c286050706180439f87af046e229c35285b92c0a26b41c389b4846f02bc10481c7807a180417782871fe61cfc04a86bb04ba071c108421b8506198435e4217842e086c0fb898f070e263210dc983070e260210bc97b070e25e210ac38107820f1c971420f8f4e1eac39f83730d75030e1c283810706030a104c1b10079030eb0683bb0185081e1c089e483cb00f41c080af07a626520e3c2e5050e0b1c04a40af807a14dc4ca80af007a18040f2820f0e6e00f430081c683cb02bc01e85330bc217a41c28383050e1af432f87810ad626644cb838507060e1c0e6d60d1335) (ReplayFast.packedGroup 6 0x4ac18081eb0f7e144c82b809f1b163bb4104832d04ca15e475c835f032622f440c84b5078a00e20e1c1eb0f7e144c1438583038e34146e3830903e2244448d94dd036e377482b809f1aba37c40ccc32d0b4e1d143d0414b9de237d40e38b40817300f4177804f01020a1c35e86bb010e14b4299853b0a6e1cc404985e10e461bbc2ff81270ea61b0c36685130bd219c432380b920ae080c12e825f05f60bfc0a581b903a607dc0cc8ea51dea380476c856b025616ac1ed81f90afd06660f587c10b0607c40e381c3123637942d5819883ef36ac0e38e3683a70bec17f85ad02aa074c0fb8da90362389c718812b05ae15ac0c383db03f32044a3c80ae83ef1efc0f5858303e2071c48d81b71b45074e70c81c71b3d055637c832905a205540d7886f057d06e60dc81d315ee2c740d7891f03e1074e2d681d3122207c457f8b43035e15ac49383db115202bc59641f18b061dfa0e9c5ad29ba51e40d78af915fa0e74230856b07b610ca0dccb451692070c597856b0b061dfc2d5839d08c20f6c4889479086506be37c834c82970bec17f8579091203dc0a587bf035e2c7457f8b2d0df20e749e841af836206bc6e685391bc506c60a6815302aa078c61c414b9c6e38045a48155035d03de2d184890af21f0453889171236539445c84af0372070c0e988d50ae6406c1ce8b2e817318e433685130bc219c432394210422027c07b85790912168c0d8814b0f8229c448b891b117212bc0dc81c303a6235405c845d208d074e1dc83c32799070e6e781c7163d06e63a29660829712242bc81b91b9a380457887bf03d636f41bf814b174a074a0dcc1b1091215e40dc81c305960cc419d8b0f03d604ac16b81af0966054c45c8c6b1846099413541c3836212242bc814d035e2d2458e87bf03860d5c0f8837f161d07c6244857902962a2c09681d3926a484c1df9202838715e40a681af15c2099419687bf161e0dfc54581e9025a22ec1af41af82560b5c25981af030d06e6244857915a6356c69881eb02560b5c3df8935096611b445e8a251036234c0c38c17029a0cec06381e283630bfc17d8331036206e41808d26837336f40d8c309060a33f207bc0f703620c241828d068363354c1808df881ef03dc6cc8d9116863bd46a98df9065a09940f582d70f7e21dc43481fd054903de28986470f82160c3bf891129ca215407b8dc915de357c6fd8d0703d60cb413285ad10f6095423680ad147e195420b80fe81ef071c1578b0881270a1c35d85e10d7a1c8c37785ff024e1b0c31c866d0d9a19c432380930406508404f81ad02e603dc6a28b331dc637a47728d8103d61f0416b832d04ca3ae448e8e6101ca0dfc5f2417382e635241808dec82e70c241828d0281ef05cc0f580f682e72ce40b98b3681ef0a1c35e86cd0c8e06c46a58ee91bde361c3e08a7105ae099448e8eb906460cac16580f718c906c614387bf02e635246f68d8505ae0cb4132835f1032399c198837f05962fa40a68bc082e7168c14386bd0d9a1aec33886470e8a29c448894dd03a61e84191832d0596307c07bc17301ed06b676f8d431bce3b845988d7f1db60c240f582d7065a09942d387450371027e2f085e9013d03de14386bd0d761bbc2ff94210676507c2f081e081270a1c35d86bd0c7219b4a808211044254cc0bf805901fe024c04e801502960482057c39d08c210ca04dc15302aa30da043c2ef0135020602782870d761af417780870102144c04dcff3068e1cfa043c2ef1e8e0d1c3a74081850e1af4331804f0c8e1aec177803d03861b34040809b0dde1c8c2ff86bf0e7e40042f485e127ce021c07b80af035a37b46e88aeb1b8a379c5cf87c106161dfc0f58467123623542d685ab1bde1a2c6ed41ad850e1aec0938b05050e1af43318647015e2ee47348e471cbe399c71c83030f7e16b43bf846729ca15ca093c68d2aa2084207bc09b0e460aba04dc2ef0db614cc318873e8103070c36682870d7a198c35d86390c8e0bbc01e84a30dde1c8c2ff86bf0d864f9c39f90010bd2178407b8087055e0202043c31b038a026c0d8408189460a1c0a580af0102049c0438b01024e128c0a580af010e071c7274087810e071c738812d03d2390423381f0810f04b40f481ad010e2c7459f81f1870e3d4455684d323e906b609681e90f82039422889170ade22e425a8387080a2c5c49a8b18824f07a425180af024e2ba45788ae715da1f040728467070e245c48d88d51172134c2574127894602bc09481271b5e36d4251814b035a03944188917117215bc25a84b31fd20e1c24487611d3906b67008dcd0ec255441c3817f152a46c2093c12903d2128c05787bf024e375c6e68df30b5a063a093c7bf02520394228891729ca22e42b784b50966049c6da84050b5a15ca093cdd50912374a040c287035a0204aa881270b5a2e643df8a7d03d604ac0e38bd9031e2f3a0e3c7cd03f502060d684a30296020437c81270d161d841d6821502fe15ac11c8a7d02aa04ac8d984d7236d02065d68bab14f62ec40408b9681ef0bbc0e1803d050e1af425186ef0d7e1cfc9f385ff0e461aec07b8221038e54040fc8058838f128c143832305f60c6c0a586bd0bc21edc13f86630c8e080c10381c7025a04a456b832d15e5071e093832d171d03de17781c3007a0a1c35e84a30dde1afc39f85e10bd2))) (q (q (ReplayFast.packedGroup 6 0x3a8c07a8383070a052c0a885c903161dac7d4856c8317052c75180f507060e140a883430b9218ec3c086690f961b0437480110e460bac18682fb04fa0a2406b81e082a31c542c794aa82971b043c086e91d4618ec334847b01ea0e041c2817300261c8c17581510296062c3b2833d0e1a0b2a0c5c30d0662229c170881c82a311ec31d87810d8206040bd853b03161d9418681510a8d062e386954282e714b40b987150e16542a0b9c58f0b6e0bf20a5c6c10f021ba407a814b070a0e04286852d2b6a1c2c38a414b829605ca0c3c53707a505ce07a838507063a8c0b9858f0ad905ce751863b0f0219a423d86c10dd21c8c17587152b3a0c3419b82fb02a31acc0a8414b81ea1804751863b0f0219a423d86c10dd21c8c17585e102961c8439f416d8b0612d44e0877682ab183c926414b8bc2083a095c5ab08c21f040ca40f59d4618ec3c0866908f61b0439180f506da0c3435d87650d0a182207ac7230d821e0437480f505d60aa207ac723054e03d439182a71d4618ec3c0866908f61b04374812b0b1e0bf4398860902961d94311815183e61aea0a5c63b0f0219a43168685297d04ae39182a70c761e0433486c10dd20bac38a959d066e0bec35987bb0e12182207acea30c761e04334847b0d821ba42f080f5041e1c5207ac5e11d4618ec3c0866908f61b04374872305d616ec3b2873f03e603d2093c1170aa65662081c2c705860bea080cf832a4103de321856907e103be87382352301031e0358f2a817301ec41c40af8a5e094c1be8844813f1b1c250409d8aaa533c6bd409b929a573a04bc02f077a109ca9740938bc61904081408f80ee03c4aeb40878702036400a40858c520832040c0d528de035a027c3850d8e18c2021c4d728bd00f612994672a061f4a01cc01b288500de01e82ef050e1af435d86470ce2013c04080870bd21784289852d0a6614ec29b80850e761bcc30f8039006e023c2d687530086024c82b820304ba097c38e88f70d8e02740f1809703ea026c57d8b27162a2a840d7839d02b6249446084e88137055404d8e25186e38541978461073a03bc933877124d1025e17d82ff012e071c36b80f70371025e04e81e30b5a025ca41892511822a5427482af1fa902760f0817e812f0abc4284043810e14dc177873b006e023c30f86f30a7614cc28985e1008616b433890570406097412f8097065206bc0aa892515e221b416782bf029a056c0f18aaa812f38ac57f8da91c4e38640d882d702560e740c384e9117e2042047c2ef0e7600dc01c861f0de6021c29b853b0a66144c2f08671013a2d247528e011dd2010c82b8ed90b560e7404f881128f222fc04b808f09d202b471b814d02a60ce40f18c6a813f04ac2bf82031c6d0276177873b006e00e430f80870a6e14ec299852d0a26191c3e0809d16722c7c57985830dae3cc448d809320ae0eb459785ab073a118481488d4813b0bbc39d80370c3e021c299809d02e6010c04385370a6600e474b86f30a2617842f486710c8e415c76785ab013e3b943188c1d04061b1c716856b011e0f6c46188a9015d027e230839d0b5607ac3e0857d0ae621e4a729479117e1df4057855109c502760f587c105de1cec01c86f3010e14dc28985e10bd219c432382870b06071c6868dcf0612024c82b8de50b560e74230857310f25394a3c88bf0efa02bc271874307b6121c244856b1bf5024e177873b0c3e010e0938210806f00e4043853b0a6614b4323828705de00dc0a58ee08073187c0b640378c3e1bcc04385370a7614cc29685130bc217a43388647013e024c76f8df31d3600dc194832d007100de6a78671008600dc634404385ae0c0409581eb0f7e16d4a4189251256205475c818704ca054401ccd8b040638ba01bc2d702561efc3cb8671050e00dc6c59057067e3b44a428925102a061c0a681de806f0b5c6a7830103d618e4125826528420d7c40c8039006e010c53580c70201024e3238671010e17a42f085130a5a14cc29d8537013e07ac3df87970de60a1c05c809d0496062c0b98d431bce06b413282d710e65374a41879d0b6a1d0c63080931cbd062e14380870a5a14cc05c81eb0de6144c2f085e90ce2191c1778583038e34141848265031617342da8217185a06643be891f0f3906663a180931b69062e043852d03d61efc3798671290624ac75c82d11b4e049e3838630813b07ac3df86710c8e0a1c177809d0b06071c6e38d5d20ae37742d88461155102760f587bf0ce205cc6a18de71d2235fc16b90571d8a16c42309485031624ac2c3858b1d723aac5f1826d14c6027412f84828173191c1778329065a02e40e38e29040635fa05ccda70406357204fc7bf16622bb458b8b3f1e62160c488891b29ba027c1a5832d036e2b7c82b8b28813f1bcca41879d0b6a169c3a18aa316762c1c049d0151fea15ba042c2870d7a1aec02780870a6e14ec299852d0a26178404086390ce2191c177803d0e621bbc391866d0bfe1b0c09380930172052c0428aed162e2cfc79885831222246ca6e81c320ae027c56f81991675070e3df86a51652097c0db81e72a662a8a042c2870c8e1b340a586390cda144c2f085e90ce2070c6a78df31d360c0409581d30d4a3b441018e2f010a15e42b78eec810b0ca423085b105ae07ac3df81b7010a2aa4435881b05420aec0c341d385ae) (ReplayFast.packedGroup 6 0xe7428b84e485d723b410642c1870606fa052c0a3014a08ac16042df885a094c2fb42dba6261b043069318818f043c129852f018e211216bc035077654ba107d2e9251e083c3119320857f12dc2768498841f0afc04c9313023e4b5caf58027020a083c3139324841f48ec97c84e1057601c4754820f05ab19e447742bf8c520afc98992e90c2a4c7c31e80130c121b0c30c932285a318f430442bf81324ba2158c29f296d086603a81050aa2086442588631aae09c2153c7f917250a9615282a71a8e1b5c6ac42a78da61b446a442a59a1634243678d02854301ac01885ec832f413c0cb85c707690a7e1769578853b0a6c9b6855726b10a6e2a9855526c50a3610895852a6e0d94165422186c60882145c063003e1f5a144d3a12c4a4962143c42302e50a1600d90a485070084874403d846600f2140c29f1bb509feb2c95ce84fb588c1484273a82614ba138c0750451020600783b52c3a0202136c55d05f909ae37586ef0a66550a134c33b0fc504c61b5836d02623d1a097c12f0189099e164818084c71034390412f8bc604ba12ec06712cd032e28a80ca849301ac20a4239ac66010211bc629108d0896036951481d31b34074403d80da00f204dc0710135086e30f84f0842f14dc1ac420f806a192207ec0fd071d0826089958a840f188c3f441af8c7606ba0fdc10f2c8907e6089889483ef045414541f580e60f8a0f9c3830d2d07c616f82a883d70464146413b824604ea07fc32f01fd077608b869883b71b2420541d9823a12e20ebc02913ed074e0098608838f18fc22540c58a6203120e1c6232ac106e62e48f6a836f189428041b58d821e0a0d8c1152b8906be3609638835b01d45c841998902014caf14195aace02120c5c6172555062630b920a830f185c8ca4173801e097c06d416d8b7257c20a9c071022a2534a0c40ef81de08c411990ec82a316fc2e086a482970454229413b804a009caee408981620222095c5bf0b821a6a07fc5b503b103d630d93c881db01d411240e9836a12ac2569340819715e407440c38c36500a05bd3210c3a4e9a059d1a1232a100487640a184664462044c0890ca609a2048c6112499011e29e942880831b0431d80f50186010414180472b361822023c0f500821c8c18a86c10f021ba4175828305f6028419b87150c76024405994210c3e1cfcb1a85e9008d02ce36087810c761c8c07a86e905d6010414180c30356052a050c63b0f021b040a8409186820ccc3b2405f88525262023c5e12b420c54785823f1aea15b2022c5c12c6d01063c0863b0cce030c39180f5062a1b0437482eb0c8e1b343a1818b0e7e4f9cb1a8fe50be2178428981870122066405b84170c6e028406580410dbe04ac338893f0f750106050821300be010402281eb008e03fc076816d02a616ac230813b016629b20a9cbdf02a63b5a059c1eb0b5604ec5fa8d950b0a04a405981dc82db2fb4777815391b2573443f40ed94ce2f9c7738edd1d9211b43e080ec81ff011c16d863508d6437c85490c521aa23ac0ab881903110116109805f035a11b40228a85166a2cdc5988b270f8a03b62d58194808b11b40f68045168e2cf40b98b2a808b0114236827103da1f1431a846b21ca437c85490d511d61294401887111aa03b41e5854b006610bca2c4041814201040d68b15163a2c5c58d8b1303da06ba065c28101fe0bec03d834301b501060f580a10362010430486231ed502de39186c10f021ba417580f50be217a40b6841d066e08f2020c0411d26294c7488e8b1d2a35c462987c50b1602da020c5850252010452b8e991d3e3a346b98c590f8202de1958153019501063e28041145629444ff8463065602dc52a81eb0b56054c71a404184e60b6c02081db08de075a0d8c9eb179a2f1c5e58bcf179206be23781738b5605ca095c1b70256282465e8cb9197632d42c581ae825704ac0d8846d0f8203940ca891911ce17bc67085ab19a104ae5088a0d0256284a0dbcb7316de278c5ba8b7716f616ac23081ed027506c666d8ce319a633a42c281af8b56143a0d6c9db138a275c4e9812b13b906663c0818b0e461b0437496350c76199c0cc876b07ce05b639180f5062a1b043c086e905d60aa4785816c8333061c36087810dd21c8c175818b0e7e178406183370f761a54389418f822a534a0c3c7810c761b043b286e90e460bac0c5873f2c6a199c07a81870f021b0438a85e10bd21c8c07a83150dd20bac11f84172b423c2c2b6418b818618ec0d541738a2a04ee3e085830331030e39180f5062a1b043c086e905d618ec300838307020e1409d816d018613340b9818786ca41e20b9c2eb0d820bec2a383370e2a1c8439f85e9233905b631d876b0eca16ec2b685e90bd6163c39f86670f4a0a0c35d413b830e11e4a3d40c381ea030c19a907881871b043c087230dd203d406182eb2b41030e36087810e461ba407a838500260e0430083150c8e1b343a182f329460d9419b823f0e2a01fc06180a1083205140b9872127cd030e091838500260e040d6818b03ce14b4ada81790276030c0b689b7138626bc3df85b5031d05b6228895f02da25720d6c96f12ea25b44b5816d8a3a0e1c0b6419990f653943bb418b92e226ac4dd89b3134626f40f385b50f82063a048c341012105463b287ad0f52052e35d85f10e7d03d636087810c76)) (q (ReplayFast.packedGroup 6 0x4764123812b0c8211e4aa787ad0172556c1c18c1d0a5610842ef850b0b3616743ad8321028d05769d2860d2761051e12c8fcb05f504ae04180090559020e0078838801311043108641070600241f885670ac20ec495c852b05fa11fc041950681ef03dc0108017215903de889801b2109002622080091aea1104310800900f258fc21d86410706020caa740eb80da01c48b940d580520074859400981d603540048441257203a482f84c908b103ae06a84410c420ec423c862107620ed427983d881ab002422086210c8220fc1d892b9101a14ac23c80e903b6035417e84130b3a086c0a2818d0a15035631085df038e05442e0845908421acc32f876705d227f2004c4410c4203541b580eb028e05240ae8311063e06ec00483b1101a11e43b387ab05f903061d883b50a060302004c6210882057432083f10ace0ec495c82fd08fe0f3c13d869f2a0e526c612875900121442075c36b088218843208f390ab20ec495c80e901ee0fc4407858d04f613047a381b481ab188406a84411e72156495c8641070603a407b83f10b1a532a074c62107623ce423c880d018a165427a85c108421c5426040d5888219040a3814902ba15640e28c510b3a0fc2065c64102564ae205fc61d274502c601a81070fb5028e0d280aa80a31b741728535076500261a08f4904be1d742dd800904060814304854f070a16f402840898c3a47f2028c1792a1a0602004c20500260144004875d01071d643044009814601443a1811b023e004c007827906820bec17f94d104060814b1f80890bc2144c3dd869304be1a343f586090eb61d340588083017e03a400481711ca6395461f8db11c0e396472b8e5b0af216a41678327039e1deca8c86a92a4d00260b8800f2c7e03a4289874305fe035407585b302fe032c0cd800908c606e42a0854327bd00260048bbe837305c417f95191d062f0c7098e7f05b20c6c193819304de349a065ce611cf239d42c180ca82ff471c15e92a082e31f143e087c31ded03ae6208c451892312c62385830b4a1f0c06540e983ce40fc7d190510aa6311206ac0d50f8605c407481e7184d03a60748dbd01d654620b8c46308c211946e58199148103ae2c1857d1bd103a62d985a5185d03566f58df7186237fc6fe85830b4a079c3e080cb8bca1dea05fc0b1017e36ec6de86cf1b6502fe05f86d30da2399a05fce830dae3992041c083017e05fa058c52902e1022604480b10d9a1cf405180510236047c0a694d10406081426380d502fe537c31580cb1d8e377c3698ed281971b3426380cb01d60bd407440eb813203aa065ca391bb637746e18de11b4607b423687c30dee032a074c6cd098e03a48f182812c01035636684c70026003ca6883410b82141c3dd86930c121d6c3a680d50372021c0748ecb1bb61b4476641b98d9a131c07593412bea0a646d840eb81d6154c8e08e8f253503ae8f98e8f267d035676a8ec70d9e3b4a058c0a300a2046c08f800f04f20d0417d94d10406081405880d5076a020c0da80ea81ab542c0bf94df01aa1cfc0da939f255e4e1c8cb93bd12a633da0dac6c10f0a1baa0b5c1b5273d02c608d811f020a003c0a6809902d60ed40bf94df01aa1cfc0da922f27be4fc49e791a3238601cc1dd86a28113028c028811b023e003ca688203040a022404c80b102d60ed40bf94df01aa1cfc0da93df279e10a48d1416b8b82020c28381b5010e4daa058c6190113028c08d800f04f20d04a68820301121eec2e0817f29be0354130408981121b3439e80a300a2046c08f801329a20d04101820504f2092c349825f0d1a18243ad874d0162542c0dc843503ca05ac951842922e907960f2861b25c5079626b8429233106e6952816b271a4df426b939482d71b347388e6f0d9e1b446f396751fd102c608d811f029a0bec17f83b5076213340b58199016206e4903935927c20a647cb93dc837306e490792091eae1c945868a4d1cfa38446248e7704ea0a8a0dcc10528fa22d443295c30c1a4d6a058c19905f60bfc05895f505124a9c9a082990c1a41a47bd8db9146636ec16982b906dd02c605880f38c1a4aa2058c6cd098e08dc2a980e9231629940588c628113028c028811b023e0d041018205011218ac0bf85c10a0e1eec3f580eba55e4e4c9cf82372691028e2e481b904be54ca044c11f29a208141d8950b0236003c13c8341040605fca6f80d501121eec3f59387272610a48cb408986821eac13040518236047c009800f029a09e41a082fb29a2080c102824b0f6e1d843da85df0bc217042dd81730ce21a4c346840d112605fc30494df0c561b2c39f84c3055e003c378831f063a1e34051944101d60c8c044805101e639141c396151ca903ce0f280f3070e34d2044c00f014602240f280f32cae02646958407221502261578bb31876066c71e4051801e028c15782ed064a01441ce8e49070e58545348c6701123baa192c2af1a360e1cb0a8d2285db11840f280f3070e026469c8f911f260bb2191c9311cc10bd6366829905e90c56969928b260a055c91b43138c1a4982185c42328410c260188304860f1334a32430580de1f6a181c7192aa60ed20f4c0330862317c29741d98852001a02ec1d900b9067e0f381e9033d09260878248860307042c9964e85ef009c01491d485e30ccc1aa82f285df0c34a5142ed8b56) (q (ReplayFast.packedGroup 6 0x1b1c1c2811f1fea0b2404f87210b7654ec3ae860884f74af495242798d86047c2e8883684eb1d74339426f8d8e17ea136c243064109862af964e84b34114a63424f8aea0162124c4710f6103e607c821d00ad091e308938e847f18749a442278462552a10dc5c50f65085630e933e840b03440bd4203a5c207ce30893748197188c06541ed84a6114a0d7c7150b8a06ba0f2c71b2bfe1c820e7c31f2ae1071e2828180838b11cc39641bb823e518a0dcc6250d8e103438d417182e2219a0cec7992729066e2b285d882e317f4797416b834e026a050c0a122b208c498a40a1846a02820a8d4eb008a52a20a2d05b029104c6a0c949f1e7903ce9a68799268d032e36187128193045c0a240c18232116a045c6290bad020e26c8e328013190431084410012022c1d8872b076a140c060847f010618843b4824f2a9d020e220862101160ed4279850307621cac060847f05fa133441c806101120024041864108260fc4407853d0b2616441ec8fa70192032c086848f115e504c1f4866c8197480409591c081931104310808b076a13cc28183b10e56030423f82fd0c82104c1f8880f0b221acc41f84cd011200241c186190192032c30e929502564ce2065c47f0de219b4098823e81931104310808b076a13cc28183b10e56030423f82fd0c82104c1f88591101e1acc41f963501960324409823e8197020c220862101160ed4279850307621cac060847f05fa190420983f10b26203c1ec8fa70559031630791708127123ca2a96768117110404580792b1a3cdc6ba8089090e024a05cc11700e2114a045c0890012110431086410172022c06583f107624ae429584cd01e6044c0b580c502a2092c0b8817fa75a184497941718c4204ac883817f04ba4a1a0b5c0890c82188422080090116032c95c84cd01e60fc41d88479090e02e421085df0b361654aec81f302d604ac9578613255505ae31095d9032e4efc959919b0396553c38582af1892312c3678c40828b155431940f3a4ca04ac91540cb8196022424384410c420ec495c852b0b6e07cc28540cb8a7a022c04480090882188432080b9257213340a2818301e6032ca07919b24ca22b40e5803118b656c2079c0f3255d051629e808b0112121c00480830882188432080b9099a16dc2b785930b1a05140b8848f289a066c0659147240243dc0b5419ba2ea441c8e0828b02ff48ac018917482d7032c0d3919b049249920a3d25b01fb1844919408bacd6110431080090c82022495c84cd011603f4095c555019503f6011860f22bd03a630e92448197045c6b28633115e1e5ca0992810d49022e044800901721874307923b264e088c8bf40898112022c78440c18012110431086410d3e541c06583168117030441c808b0882188448283b109d604ac07e40c1888219041f880830116126c27a84eb018a52e48d4408981120304045844101d2545c095c5e300121104310864108f211fc1fa869f2a0e241427d831681d311044f9812b01d2496a095c44113e61904915800924ca020c05c849b07e252e427a84eb209e0abc062926105fa49743b7859d0b36312c5e1819b1cf103f62b1826c81d311044f980830ac6157417e84eb093a1b0c18940c18112002404184410c42190406083f507e2018403c853d07624ae429585b7042a17ac2c9858d01d20f6492c93a322764a9c7d391f501fa296a074c4410c8203041f8800907ea4ae42db82150b1a164c29e807900c2020c9cd913b254e08d4113884b104a296c8fa81490526063c9a040c1818254249cd40c181121104310841324b20ed427980c081134ae405c808901d204ac8c88031088235d489d86210c82051c062815104964a9c087825d25cd051e220852b2a2d04ae04480e900121104310864101720fd41f880610a7a4a9c8c893a3021e072c0d180fd90462094424890d13e903a600484410c4219041d892b90a5613ec27a80c507e2157407e82fc818b104c20782fc81171104310864107624ae427a8491018a0fc2044c0e900121104310864101160fd41f880790ac615741d892b90a5613ec04480fd88fe1212045d2b90882545c27a84eb082213ec0a680b9209e00240418479100e031441c8421297201842ce82af2a26465495593b3227e4d14018810f03960aeca908b532a96022c43140e98106110431080b9273603a407e958d00c201e41d892b908f213349539191084244ec08781cb006216742ca8235044e21144258c5b104a56c40ce8183034e05148fa40fd81d2163c049c0090c4215bc2dd809281d34e6c220864101720fd41f8806100f214f495391912276043c0e58235294d002631086410706250c004408985fa10842db83f08013110431083b1257214ac266883900c220fc04180090c820e0c60e824723b2558c0a383f108f203a409584130382030417e81c702a2170432f866304961d9c19982f306d60c346cd817f02d60224977929525ba055c9204089811208c430e9142811303f4044416b85b618740b5417f854a05fc16d8231036b187489d417f82e205fcadb84ab094e08c4878417fa95a122a0b8c10d03ba044c8d5412b88821904123814702560fc20a3c4410c420ec495c852b0c82159c262412b907e090c12384410c4219041d884792a9e1d6c3d6883f0842166c2ce94c102560c841758441010620fc31083b12572) (ReplayFast.packedGroup 6 0x3f627280b281df183c91540c38c1e03f2059c3db070218a409286c9018613ec137855b2b46003c08e80e7183a18240aa956b06920afc2828263083606e42ec82c3058e04dc3b38a9b20f202a410180ef20d20f6c314855b084609bc07380b30281080e83486290702307413780e706523a9c9fc927d2c5e4b1a061c12501861b242a7863b1d4d030e09280c3040610848bf42038c52220c19481d729ae4ba492d93a709ce4e92061c463024a111403786290652080c9d492e924b60a5c06142038c520e0430a86c90c1218ec9fd861b263d055636486290fbe568c0458457069204747e185d8824b0b8c13c8305024a080c037826f053218a4363855b08460a8c2438557172200c40aa9596824b18a427d86c707b6156cad183810c12141433987530a6e1c84151826f023a3e3c1598299032e108c25b860f055e01bc932920100620c240e58f6510c6049454c45058b8a1a4422b44b78aae28bc44c943b12163d12171c2e304f20c16307861122f10b8e17184b7060a09e2280c5e108ad0c161828629059e183430892ee860b00c407e42e3860a238425b8501268614149a5934d0c164d1406582e3268d141630693488a07183430892dc8a0318a418944cf899e4bca25bc60f04f110062118a2e869b10040fa42638c4a098a024c02d00910ba6363834c837313ec0dc411382260ba219ac3352bf50afe25b82be89ef0424ae1412f8a6204ba10bc5e1042d0226243808885b7045c16d44f3805243ba065c3850195075e1c28e5c81ef075c07b44f182361f22276c6272c3d079e0f38e3489d30454b1544e780da55fa0a5c0710295025e00e809688c7118c96b4445888a45fa061c031286e0aec06144e5822a0a62271cf99145d1356b2f92f2899f186c9df44738c2e4ed20cac191032909e6267847309fa1f7c211829909be4c9c27e862904f2135226fc115145e306444c827d849650ec13e44dba5da02bc97844d58c365012239c4cf053211cc993917f0a1248ea239c4730842045403a838500621424b178f550fb65004a02884b019658449ff44d380625862267d2d7099e13f4314827908c5133e14c918d249a14249ba448580e6045c24244c98c1e4b8a261c4c325a9131e306930c898b036497344c381324b3a260c61d27550c9608a83248093061402444bda836449225cc61108e512d630e941b227912ce2a980731ef63e7ca2d81b0895f47ec08d925e895b51a406d44a78c22129a255c1ff0531129ea0d91508353044c0d444a5a6ba185499f44a185ca218a24dc617278d125e023823e808b1d8c022876a89231844225423f8c3608fa247d59d008a1c52245c4272bd11226931811b23fd1216006889d2bd1120e213830c8903467c307918e88ff186c30e939288fb18449b8447b8c36498223cc385183911d6014802523e511ce30e925a88df00a48ef446d89fa23fa179c6c905e507fe0ff8201031d11ae308926c88d30a84a4883a688cb184490444638c364dca230d4131c95117630890da88b700a412344598c3a4e5222ac2b30c5d10de08b85532ae50a4e1c08436828b0a4c0a2444b8c3a4e3a222c61b234d1106308919e887718449e242398d8208e221ac61127510f4e30893dc86f701cc03590ea866f1b24321833686a3108cb1043378c1e0f4a044d1d90d9201e4044837b06a20cda219c119022648c2217c6192661108630e9192883b18748c541ed80da07b220ccea7263d101e203860f20fd1056b2e9232882743bcaee441188ea199a207d23b0c1a4902206d185081718348bf4407a8d64baa202d1790046439a1fcd2f1004644821fad2ed0c1e4c821f9d63b22f10fc6a2992fa87d30f1497c43e7a22a002488e43e3894601044ab43dd802e44821ecc4cd039223fa1eac3fb265a3a8c99b43d3841e074a1e5c61523010f2697483c78c1a4bba1e2c60d25fd0f0e30e83728783187430b925c877318741dc43bf8c224d0a1dcc6172689051608b84a3091205121d8c02928ed0eb630e9596870f18741c343ab8c2e4eca1cfc61124250e7630893aa871f184489643878c364e7a1bfc617225d0df630890de86f718941f943758c3a184430b93a486e718448c9436f8c224e9a1b6c61d0c36465a1b3d51127050d9630e835e86c7495414a811b23e10d7e30b938286bb00a4ae4435b8c224d921acc6110c3a4e621abc61127310cde2b486430ab23cb41d486b90bc20cda1a8c5ff0ad20d4432183f92b3e0eac21f884e86a313acaca434f8c3a18449c0434d89ee3f0c24c43378f760d8419b8f288697187430d9386868718749ce4339a85e595219ac099250d0cce25f8040808f3bec02381bc864b04641924047899a011a0e3c379059258947d981c70b8e54e2198c11100360c72197c02d06450ca636482a2864b133c96142bd8c3a0af2191cb910512531a18fc28929dd0c7601683128637133429e809e862f00c40f6431380ea5994a968452861b1de4a618b90850313fc14042f581f63fea179c55f09790bb615d8031286d0bae44d965485d300d422a42e5804a02c215fc6c7057e1cc43aa42db823204348df42d98496023a003c427000d0b4e3618880859f13f413c4299acd60a6215ec61125510ae6b349286854b133440242a389fa29bc08f85d085334aa4308928682fb05e4a8d817c809b05f4109804c8513108ca1242818c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x18a498592d3261e028c8bd407d8882043c314803108b607ec3ed82b310964a04108403d807a190c364854e807b00f4364805100fa047c14c810500b6153c31d869d0166031c018822504a6059c0a5825d25a501f61c08015007a01f2044d08d25c9016eaf0913900424b9201ec089007a0a6408f811d001e1b2402884870a9e18ec34e80b3018e029c0f0814700b5031e8c786152341029e05382892c4102ce9c8861527d5029e31481fb018e0acc21181350a22084482a819906aa029a02dc1630542016c1ae92d280b718a411481e2807b00f4044805100b6120414c86c9011618a4151826f0165031e0fd952d0fe902ce266862900a20a340a481fb056602ae09a8511044254d202dc08905321b2431482a3007a01440a48481021e0e0400a80610d92022c27a84eb099a18a40e5803103f61f441598c5b026a08440b082f10a92060c17a87f70aca034c3b3403d84de1b2401e84fd011500f6028808902c61b2404584cd09d613d414c80c7007a241c059805b017a470c15081cb01560aeca64933e81570014000871108964c1a02dc4f509d618a404486c907020bcc17e83cf01f60bd482a805b027a53a410e80ab296609047f68361061e1aaa059c4bf04c20bf41e780fb049d00f6028808902c60a6406386c9011613d427584cd0c521fdc24f853d079e03ec17a803d20aa093cabd81831106108c0598211049622940a4d26d0c1e495a059c4cd00a20acc1658361055605240d280b324e6183493640c78c5240b414280c527224e54051c2bb018d00f63148163079e03ec17a90552af6016c0c1842329d208740bb803d0422092c1aa82410146054a01ec2b3059600f41b081a511e1058e8c7802922f500f6059926f24e249b401e9236816700140018001039631740b14059a75a00a4993405180a20164059826f038b047409d405187b6014402c814700a201641ed82c309f618942ad95a30a0255720dcd2ed003a42da0a3c4fb0c4a1b241c083d104de0eccad183b5183a04740738565033655ac0e281b90996098c370876729460c4418787e680b302cc02c81472992051c02c95c10165051e02882c3028d0a861508029004e46b205ec0bd0052009c8ed42b7a5da009c8eb41478166014414c80590c520ca411482a103c6051a150d233004a46c2114c0272069078e05e82bb018e4bb401291fa817b4bc401291fe80b302cc05e81e3023a08a402882c305e61b24314808b0652133427584f505fa0f3c82a842308ee01640c181770531078e8bb8029231505de00081e300524b6c0bb923083c7491c9a381778396094cad89451054102f608e822900a20b0c17986c9016618a4045832909d613d417e83cf20aa11dc23880592af6060c0bb8299017a051c01483f2828f07fc8bc40bda0aa108c08e808b099a02f40a38001039656c462d885d2c8654849dc40bd8052597482a8423000600040e595b110161e8c05e824b29160b2c7f39631071630ea0bbc1e302ee0d840f7422980a202cc1d58299018a40b43148329050a000c0eb828d049608a443082b6850b0a1483942b7ac82548415b40518166014431284fb04de0ed4211811d0d8e00142438299080a572425b92f3081700949004405800a00a401394c9096e47721d8c6b5217a00648ef41e1876253ca028c051080904ee42c813b09e643c2028c05109fa047c05983db0c521d4c3ef8423053207840bd846d0c5608341258c190daa4b84014934c818b0314014801d215510161ed80b300a20a6427e8005205a031431487df03c20b3c21181bb099e0acc27140c5a59e006c85e405180a20314059805105060a6403f8005000610148bc91772312461c01385572a42218c42f8825285e24240d081f50e920ffc2058450880b0144059802903fe462a141c40500520a0a1d5c3ab211e00a484843ab803600748bc4051816601441d592310052491a1d5c4ab082905967b192f080a301440598165081a4b6c97083ab25bd1036014934726964d341d5c42d015d059602880b30956059499a842d2c860a620b2c0030532072c2ab81650fb20aec216933286db4bb4011911c856f10b49dc4193823a00520b2c1cb0611014613c862101660e040c980510d861c4c0b282bb07564bc20b2c005056e4bcc0b28290856f000c0128299039606c429e85571df64802028c0b3000a014497893c1277a50fc0b2c863104a0a642ab8f3c80a3188415d80b3000a000414c82af032e072ca908c3310ba0c0c0288c5b189a312437a8164832702cc0148193049b032c2034193816640b4014862100060a6415781970daa072c10f873b18921f0c1b68fcf26764cdc99284df0aae525c3948727084a10ac0d881310ee21dcc15b824d03250db615d81b10aae4ce439293268613155c0d840c5818a45ba182c6c301f90b8e08391ca858718840eb4297a0d20dd420c4279a8c24d0c30892ce80d301a4873423f821646b20b7c16f0c1a1864974415d8c36187421a4137881e187423d4125847e258207ec36d081903bea89815d0c32187499540b3816603f4314832901de080c314832901de183c09240ef8c520ca43648111022a075c2a7863b01de45c493f952924f903f631480fd026e0b3c281827883c350742e381c303c104de07e80b3026e183c101d247021e4a6a0aad1df020e491a09bc0fd01660496926810f2539) (ReplayFast.packedGroup 6 0x55720b1c6c70c4a0e0430484fb07665574ab6853704ea1262081c0510062156c1e8843d0d8e18941c0860904de047400784fb1e5e0eccad1800b036e096c099819502060dac0b1960f29b619143a087210f1a12ec74286ef02da568433741638d8e18ec0cd884f0f12166412482ad03ca41f43af826c8207040c476851082c304240d6414d832602f20a4c6190c3a447a0a3c15d079103be0e2801481d3562410d83b481b71e5ca1040b780ea01c413d40818f32418a028c0510062113c05b860f0c224bb2028c0510531014e31e880880a3014c0288080818703a493240818186496c30e923a80a718a401888090c7a0a5a028c0ef021e00c4028800f023a01c406d80bd00a64b7c9b0934b26f6155cb3391330102432c01694f901462e44410824b084612b2040c62901e20204ab48423011e04061258c1880a7047405e8071021e18a401881470c3a4cec987814909be33e4211808100a6415206dc0ef0062014408e82af04f201c4007810f0c520aec754887d0522092c42e886310be522cac2813f12120c0c1658361067607c406d8423029a185430e860f264e1e6407e81010dfa1d1c6df84d10a8a25120a6d42f029a4bcc51792e4829b18440fe8dbf0f324eb2028c0510bce051a0a4d0b9063a4c3a0a3c39d25e10146077867100620e040289461028e01fc25e4147a59e4d3499f80f3224a155c118874b06d2573a028c07101de0abc087862900620aec75482910496218ca459585285e0c0c165833b00a2052430e860f26a2051a0a4c2bb0522218c9a8813b02fe1f6c3cc80fd02b23132028c10f05760a44431942f00624d44028861d0c1e051e9839327069a446a028c17f0f3203f408084cd0aae06f402840ef8d9204d47ef80ee826b220c14b40fd8f3223ba07dc63d253d03e622988632c4d031e84580508117022c20340b5a5e6008c89140b3898e4c1a028d38f0c1a4e4a018c03100a202cc00480888167014401880091e1a11fc3618292814f18741b7408b8c7a153a03ecf4b25e5018630e9396807b04540f6403180fa00f40308031259e185496c863d0a9e1b0cb09403188fa00c420e8487075a121c1ae8105018d00c613782c1083a18a401881f30c3a491c07c934a8063053401882530c3a022a051c10f08a5022e892820304b90186314808b00c2029c051916c814f0184045861d0c5245bc051c2cf01f90186045862901460184976923f059e10ba030c0a3011601f42438061023e57e430a95e70c7a153c361840e80c3028c045862900fa00f41c0826f058200541578061014e02d4059922901f24a5a059c629022a094c2978ea910960acc1089535067e0d040dd90f92486572c3cc80b3015d02d69198f4d0846136a053d24525e60b3cb2f40a3811601f405180a7023e06ca053c6290582187492f92ad22820b3c1f793b68147022c03e803d0146187424395f5052a3dfc139885e814709bc16080a30c3a029a059c0b51899029e31480a724c64ac48a282cf07de4ef2053c629015e108c3088f4d24b5028e314861d24ca4acc8a382cf07de4efa045c07d0116029c8bc861501464602053c61d00fa022c0c380a38c7a0c142a7408b822201f401e80a70166028c97680fb023a185415b9293265201ac31e808b0a9e1b1c99940fb873609bc160933307ce008c09e40a38062044407d80a3023a185409a86c70a9e18f417b81ec826b185408e8135252218f4169854e826b00c4088806b039604d413b808b1eca14f48ed932d034e0ea48904135827602f417b8799075214f408040a3806204441c0826f0582005405193e3004607b2051c031022207b431480a307f103ee07d811d250e01ac0a3813525e1051e08887990116040409d853d0752101a07dc62904de4bc40519286816701f4059861d01f504f6088806d011503ee018811101f604748fd92ad004a0a54035835281f704441c0826f058200549dc914100c20aec118887c8167187403e80b3023a034cae380fb026b156c211964281f718a40f140b3806204441c0826f0582005403081ed022200841298ea905764512053c0310222029c08e80b3266a4bcc8ee802703d902ce08e811101664eec9669227005218540358295280e0bb431e940b0d8e153a059c11d0c3a0444959920100d6009414a82ed27820d442ad40a78c520e04137801500c2029c99a933b01464a62053c111014e4eeca0580290115029e30e86292782028c959408b8062225a03ec051014e016c0458105023e0a641bd807d261648dc18b917a80fb022c314811f032e00f41578299023a029c028807d09f61b1c38f855b2b46153c10b956b069214140f281c109321b947f4861d267e0a548f9407d823e0144235805108820a6403e87df084602ca07ccf4d084602ba069c111018f00c40f640a78116047c0288149007a0abc045811f023a041414c862900a201f43ef95a3084655ac22b83490bc2029c363871f05d2098c2a784992aba199437287330dc20b1c32280f905f608f419081a5018e4c2cb21917a818f01c423a84410062072c7b240a7814e1104059c61d01a501f60288071099a13ec03e80a681170a6401e8051070209bc00a80610166031c04587df0d86108c07d930b261e45ec057931081f7014423f40d3a7224e540579396818f13f40a440b384de0144053807d099a022c361847e814f)) (q (ReplayFast.packedGroup 6 0x45b204fc10f02224a12026c6270355007602a803b070a0134000801d004e027c858805b239e506c0dc917a813f00ec1c28fb9004640b4160813b0506027c89080af03d20c1c05a404d809a423402a404d81be01547b4804c813f063427f809f11fe158c068405da5be4a5c01e9186809b00ec160839b04c601340c681db04c2190c364856928ca0bcc02e8efb008a13e410f8151039e1e1c155814283b7076c12e92df022a4a5a026c2630582042c026826103b60972131c4ff06f2027c2de826683b702bcb1d404d8326190c364856903b6519404f84cd008a165c8218781009a0f2a130d2e125324624019803c84bb461c01981ec83670e1430a81b32c1506ae1c296710356101a06fc05501be4232127c31105f1037e02a803b1ed2037a0fcd1db015e45a206fc1fd070a005406f81f9215645dc1de84311e4e14ba0fcc11503f1037e0fe93e3214e45cc06f843104a60a9c29740af886202ba0fcc1fd0449042e4fc810b250906ce96c81ab8d860b4202ac03b25ca0154919838503560b04077807b250e56ec8bc41aba59e0e14160911300ce07444319521028e0a5cae892f0817707a43f7815b1d51015605d82c12226019c96781ab036604ec7b4917904a63aa402a81e883cb13340f441aba59e06cc160911300ce00ec0d587fb28ca45e4266804c835700ec160838503ca01ec65281aa83cb45e40198220835701ec15791cd22264a1c0d392f3070a051c14b86c3060218f40d5860925e20fdc3cc85630f662f1205dc0bb058203da05dd2cf017601c494340bb817606ce08a9286817742b49749499086206ca01dc3f5025e00ec05d807503ca109c91987ff28ba4bcc251814700820a5a05dc03b017607e418a40bba5ca48cc94380bb036507e616091a500ce079615a8cb0807700ec097419988aa068a01dc1990076109c1bc824b03ca0a620ccc03b084e066414c8d6d0bcd07161ca86ae8333087481e9286832701b403390e6809b00cc21887788077022401d8259033201340198f692c75013616081bb009a008c7b490e7086214bc4228391145901360c9804c837701c40dd41998582096496792872226066400088591ed245e40dcc43104a61fbc1ec81e883330b048898199006606ce7b49178833301c43ea800d08a600f4a09824b22f207141bc807b25d608740d941938c32183c1c18627264659cc14b404d8bce003444684d7074a0e34a3a404b86aa23b201dc03b25da4c5c025923f04ba4a4a025c03b216e06e498b92db25264bb41de811900e200bc3e8867f0fe2133426b804d266500ee01d842700ea012c0cc8193053240b424290b32472043c04b4193833201d4973923309b250a42a99286809700ec0258299205a01d421381932166154c6b690b90337564c2fb4193884e00bc04b8485022a4b5206bc42701ab01d4a9783890271012e01d8075084e4b9c856802f0532154c2429429009607243ec404b899a099c10e403b849e00ec0259305216202dc91b801d04c1012e0cc819b2166035491c928d077a01c408781930cfe54bc3e8917d09c2108c3f8807b2636189c96a814b0496035c10680dd0095066e7b4819b003a41cc1d580bb214d066e0758263022e066c0fc80bb077a423a131d0a7245209861de81f884bb01c415a403ba5ca4b9c7b4803a849f093c972930521620a6405b802f003a0ef408b867f0fa2133426b87f1009a4c3a127cf69007e093c859917d077a10c477f8273110d093e01f81fd04b2093c855908f214e10c401e852f0722146212cc11702324a12127c3bd003a03ac3e8952f0cfe1fc421884cd09ae01348c3403f83fa42b48bc9287259e094c218803d0a5e2114a0a87f3007d0136164804d09d9066e83990a122da0ef40cd403ba15a45e4919843100da00ea124c38305a248f2123cd75052d09060de92d5021a472a11ec119087108a683592e6844b07b4b1d422183da45e210ed2e709ae4bc210dc53d013f13fc04f4217a6321834989421187ba42e201dc03b07d502ee218825308d100ee017843104a600ec1d39491017500fe1d1803f1725080e019803522d907f6019802f211d070600c81c083f7019c88b41f18806007c09c41e58aa617da0f1c01923b9072e08a81192519042e08a810a838b019caed41c18296114c085c10b237906f6085811923a106ee0339102836718f4750419b886201b43514199805e00d48504197a3b64cec94b91210aaa01920caca5b2235064e218806b2a5d061e26492f8830708c4a70417b80de00ac0bcc259172105de2a8879912260a241754171806205b611b829882cf002c1ac4163a85e13a2028c051053104d642588632c4e09c202ac2b30549014602a805125ca014484640558c3a091c028c27902c601442a986290016036408a80730f8e586c413886503460a440e482b30a2201540bc813482c7002c0b192e7046e4b3a0b1c163046e09e20b1c00b06ad04d613c8157196104be21c92e6819b187409a8146806300c4028c00b1e1100c600593990c224b9a005c00b023e13f401880cd00a2110c7978171075e17fc097849c819f01cc184405180a20336005811f0702005400584fd0ea61f7c08f8031019a033c0bd80550109040e08a828e80a3002c08f84fd006218a43ef955d089a17a4ab684b0801700c4028862509f60ecc005855b0d8e040c0b1960f0a6e) (ReplayFast.packedGroup 6 0x61a006c27901820ae403e8019001a0144120812f00de036416090310952027406890e680df473406891788033030400680511dfa180c045400d8482035400c92d523964b8485583b122ee4a14015806b0aaa003445a8c43259d006606a806f23a242cc8be928d0032035a064c06b0aaa00acb16963d0fae22d44318823019235ea05ed0b9038e4282037c0d50182090403780ef0aaa043c03881e10216044401584d322f245b462181c7115e02f48c34111801a22d46218220821f424c068908e8217035c8b440efa2e6429c8de80eb04a600ac0e0406fa17601bc94c918901af00ac01e40d58182090403e80d525aa42ac1d880d725a64a140398555064605dc01692df038e48c206bd2d5250a1554855844300e21f7c2668913298e4b7c0168fb324610356060803100fa035c06082992c0a0e4c15780d5046e0c5497240d7818201ec06b808725cd035e060844300fa035c2aa8247088601ec837812101b23ecc8e6911325e2296ca4a8a6081af01ec043928681ab0a6431481c701d239ec3cc8237261d032606481a081a315541cc8253109621240a988b328761234064c12d0205030600e8186817b242453040bb8aa205ea05ad0b5005a48ea04fc27d0fad01be0f190ba80d300d47a1405d8046446a02ac77906362e42026c06f00d1012e1c2811f1f7100fe08c803e808f005c88b403f8aaa511a00ec001003a00fc02583f5023a121c08280472c024a14a648071066e4b4c21382d725ad011e08f811d090e004c023804d006a0a64038833700aa009c8e7868f23a647541dd83ff06ed0156add8071006a0414916814b0fa2092c3f880d70026003caef917b0d1e189c12d9309041a575c11a821301ba445c02480f12161013600981052bf60a84038868f2aca579c3219237084e025c1ff90a129b219440a0916d049608d412d808f21f1011e08e8743020a015401a829900e2011c7e98fcf017a476c91681d1066e569c1158863261e227427b804d07aa54aa02ac11f1961012e000803f023e0474243801d0e86004c08292ed1f623eb4afc92cf239a4a1c01a80712b7645e402392f100961a3cab2825b25ca4bac213861303e24bbc88982bf009a0784047948925d2092c1db88dc809b109c0388047006a48b40a595a70ef206b4a97813904a2238c28b84dd0a86119c329867a808f0aec270804c807f000401f8001098600040238099025d011e000801d0026011c34784068097190cab240478096000c0008105043a4bc402382bb009b23bc27786791d51012e9738001003a004c025804d2aca190c972842700ea0faa026c01324661a3cab2837925d6190c125864b25c9012e973821d25e2011c01a928700e2052c16a83ea808f0874973928700e2011c97284270aa60302023c001020a48cc08d92f125ce007400792e9078e0a5c1cb83e31b2d0076000801d07ea011c08f811d020a012c91892e1250a532401a95a7113a173c969860f041e06ca025c11d0096009c818404b8096047c08e810500aa32c401a966b2b4e227430785cf009a4c1a02ac105248a4a648ee803500e2052c31380b10496218c326404b823e0474009800f0096009c0a682a100764772025c11f020a012c02a805d013e00d401d80d7261d027e91b8f872485017602e803b0bcd017608f86192482183c30a86c3041e092202ac33500764a5a025d24526764a6401a82bb00e255f2023c11f023a121c009800f2bf24bcc9679287006a56ec01d917925e2096c02380ef03c2011404792e50496109c60c404780aa0114972401d8002007401fd2ed01324c5a00ec001007e4b9c9798001003a012c02392e48097109c3ff96632b2648ca023c001003a004c022c1472ba2101a00ec01d007f0264784403b89c203f200ed2e725e60874978879901924a1a000c3f5000200ec101801d07e6109c03a803f04a609c43288389108a5054291403f84a648cc967810f017500ee01d801d000200fc02380452c75011e8bc8045808a0794a4e40458a7a0b7a01fc03b000200742138045007e00ccb1d403f807600742138001008a00fc025807500ba035c023802703f24772025c4ff06f213b4133833f0095017603a810b008f011cb384045a5e645e426d821b05bd00fe0fe842707b600fc816829904c20a0447d805c8003007401d8045016a0e14a0d8075013e034400080750222120a068c09f016a0e14a0d8075084e48cc01a80d1061902d61c2941b00ea109c05a809f01aa0006000813b0046011c0a440d581aa044601a965c813f0a6404f8115246102d603a9233006a015405a813a81bf037c088823e821f48cc08892ce81bf0b8c9184055884e48cc96792f302220fb4189862725e1011602a801d0076037c1ed838528360a641408297008a0cccb384045884e0a5c022853d2caa226430790351046065206fc03b00aa00741ed82990502179c21388fb1e95011631d86c9293a127c24780450b2e410a068c13b008e051a05ac0470791015600e842707b600ec1c2941b2226015414c828120d24bac05a853d2caa051c44c83331046296c8e640b5a93a02be247814680ab109c1ed92f305320a0447d92f0803b0154846801d00aa00ec0578f69000a000c0008385016a10c4129965d03d21fbcadd815b1d524a1205ac1bf050502be00e80551ed2080c057809f044902be9189229007a))) (q (q (ReplayFast.packedGroup 6 0x551491b4159a0b6392a0a5c01d25c503f6157802f028609640dd8f690726581407e86232a020a64159814f00ca035496f8fd70362052c26681c9042223fc54f40d59ada135c2118f95205603540a9406580ca4b420a9c6231fae04ac31c92d8829f054c97a40fd803a4b4497e93010f32244c07e8e7b099a1d843da82c50301050e97093032532007431195011ed24c447eb816109ae0b2499d412986b2035e00e92f6813b10cc91890ab25a6035c04e40b5823218a484683130c1e02d2072d25722720394868410da69a491c3ff933e82134d349a58007267d03f6338801d26064c0491a907101f9015e47680568207189c07fc15d02860dd2042c5570f3223eca4984230cee092c82a8ef30322021205fc107005a06146c6402f805e02fc01840e180ce060a05fc0bf005e3da4028829907260b6c08181c701c203fc8f0909507620a6c038832f235d03fe05b84e9046e426c81391b481c3096c0db81c703be18a402882b105b60abc14c844f01fe01c414d802504b606dc3dc86f300a218a410a81092c3605e473d8b09188a209c3f0814f0342506407081292919042601290cd065e494a081c2db055e3da41c9802f053202fc227862901d2040c08491e923da47840bb91ee821305c4907920d18124842081c2af0532113c07f829b0c5203a408187c72c361f84a0c8e7b049602140c88e750c3a19d49a34103a6be4d849b187991cf503fe31482af053218740b880b7272e155404940e580ce08c41f040db8c2e489205fc02f089e18a4006933523ae3da498585510532586c4138a5b26a2447204acd651d7e22bc15994132502522a017c02f069e061a049c025021a02b414a861709d258a40818db7104a22ccb1e885f05ce0aa418c81a10346503c4848e7901ca05643a58911106603fa032c0750522218c42f942f282624241f29433084633d44fa92fa805f3da403280930c4e0a643798393016e036c01795012b4a0acc0ee80bf07a6155c08491e3236e0cc443e909d0462025487941098aae077415780ef027244ac92580950562091486140bfa4364db493d829505ca218c0fb402f8c4e1bcc05f802f240e48548f181630b9d00be05b8393021200941e98557027203bc9b4912b084e02540d6802f218503be2ab802502120c4c08184e9006a217c412942f282624240d18a2f283203843a540b980e650bc459963d2bda28ba032c09305b63da414c82af072602dc03280b92a02569415980ef0aaa266c0ca8197033646bc23781a88337155401281390352506c87d41958aaa06548f09545236906562aa8025022611aa077c0ef032e47bc0ca925281df4d8c9089277094203ba05ccf6901260abc03280b705b60a641c9819b0aaa266c0d58197017247a421387ff1832564c8d740b98aaa009409c81a90172025489890fb084e04060808378817306a40d98427219249440178379049602e20d9cc19090a092c1bc9530835711942aa8139094d066e05b8061032e47bc0cb9379084e154c012819b0291019616d86270532096c1c9801d2c0a097ca8095a505660584032899b0356005403b8412814b444405290f8835706a40a5923082c34b849889245014b13647eb40939ed2024c14c8393016e036c1e980a502c202fc2ab8095073e155c0848139036905861cf8623004a04240b0802f06f90586189835a814b058405f8557012a06ac7c39219014a45720d5d21522b602960848138812b506c03b80f11336029404a824e82c306ac2ab81b327ea438490c8427005e006c0b041b39f0e0d0a0d5d3f72436438c2138109004a52649f940db9ed20e4c00e928d2c0a4744a8095bd05664a3415792d513360a44a0d8863079a4462049cf6901b6024a0d3c0210351065601281a882f7154c15984d71ada1e7c7ca8d891676108c45688af027e504c38086ff0c3618443cb87bf065a149c16e86a10e5e0b8448182ff1d720994ae740db816e0e4c15782db032a097c311950105320acc0bd8553032e06ac06cc55309ae35b47ca8423115a04fc38080db01b105ee10a829102f6218a0cac2db055e02dc0ca82990aa6065c0d381aba3da04e44cd941b2265069e6b6842708f9065e274942f116657a47ca81ff074258f20cac2db04f6065414d936126be511c9b1419589d205ee459845902d7135c6b2806081273da400e86232a020acc0b54065a39e48dc049803521620194047911682d70a640a98279096601dc7cf8fd70742135c0cb4153a5a64c4498784d71d7d0546014840a8297154414883131df2218c1d0833882934de4929842707d5024e08684d90125050e1c19672827308c40b5412d8c22130204dc09b022e4b2a093c06711b5040e14a8102822315540389492821f187430b92ab276a00fc1dc409ba596458c9119409034e08c42aa809a82174434897803f22c903be14a81ea81d7135c32b40d98c2e18449b7841f27f9035e03a81fa801b19c400640d599ea22ba04ec551005a05e2037c0eb248a45b4914957524850036060806f001a0344028405780ae0a7c17d406f813a030403781e107e617d40188127053101be060800d00de0346249816e813b0304006809d01674b3c30a92d91106049204ec0c1001a18a4472803101170a6411b806fa60e182c306930911064c3200cc62911ca006498488830165006631488e50415003600e800d0016) (ReplayFast.packedGroup 6 0x54041598623053202dc01f80110966022201fc1190522218ca17882510ba04fcb3d941b0136154c7eb94330342135c01f887c81374c3c983930d09ae34fa01fc08d2241001e01f8031000d024e26292d4800f00fc1ac80070136016c0498298814300d40d6409b807e04a2032c55703ea0fec0324093807e001c082931d01ae4b549828053aa020acc14880cf10c60724a17840102e500fe01f844f000e014c04c960d0726041415780932c4a026c0288299016e0284923933f018a0cbc85e40a189d208dc868902724ad026e04c92e5259e026c97940938c5202640748e7b012602840b8819d27210286079934a80a7001c01f86291e5e13340298099013a02841dc80950315028604c8472813b026496792f3012a4a1a04dc6290431024e9cb81712699021600692ec80c304dc94c403f80c2001c04c8105001e02b404d803f27163fc499e937d0aa201d414c84e909660214412942f1166068c0d094332caa3e5403bc5af064e161422f8076807f001c04c82992c2a0e4c157803f0ce2097c31195012046359c1598093267e4d340ac9125013a048cb0384d9035240f42f980c4813b0264090964d038605a40ba817b2695024e0388197272e05140918092807f026401f933f268e4d3408684270202042201fc071013213a40cb88b3272e4e44a07803f09b24e5492b95f30c4e046c049409b80c2001c04c800f25ca4b3c97192f3003a540415984b31df2136419a402d80ea54041598105017e00b40e48287035901de0ad851503cd0196082800f00e2573c78081a080c30194030800700b60264009810500ee026c99e929b268e1554a23934b0c4e0ee431e84950249026e04c8105001e026c951855500e213a441281a1034a0d7c20b907d0152433c115902706c6063a04dc05b0132026c1d48d750c7a105c223856f2b1e164411d84108137185c95593af007e040c9d94085a4f213a2033c61725050196030800700b60264082807700ca4cf494d9125220a155401081390226581a032c103013201943238067220e44dc8a2803f2281019e04c81271092242c0339389270a59f49514067824e2124485884b1166211409f810501c20a5403380210132074424484af288e03ac3cd87990a7e147c3a386111289019604c8243010a019489b4085820a0084033812701c2212c14a836501320744244810f095d019615780650a1a0214690823322c2042c8b1408589ae136488040658236019430b810b013501de003809902fd019630b916080c3001c060805b84be188ca8084490c82057c8338268800f001c018800706b2001c7b482990726035c98296050c465404159931d00e64b5415781150522266c43e886310be506c050942f2826242400ac40113e9001e003861d002a113c7b49351000e0a640389605072618a402882af01ee04dc02d81c7016a027202dc085053100be02d8113246d0056003861d1ed200bc3118299022e54041599605002a4c0c03292f4802b3da4b02802f2a020acc14c82af0726001c03080772b4a005405240778532053c03b8863285e02e41ca81f480ef01cc08b829101aa4b7a030c62325c24c440b08fd72b4a22c200ac07713360052017c0070c3a0074353400781fa001c7b4802f05320144314935100c2085413f8231071d018614c80710aaa045c9a88095046e13a426688250346072489c80ed01c900be00380fd1ed20a640f9823700c1001e06c802f01fa3da41c98149000e3da414c80710aaa5404159825f0ce20abc0918d67028a4cfc99e8159224905162aa8117015a13a40d8887d044e2094459832b045e08b40d08d7b04aa161442b4007805e03f47b4814901b20a640a28007267e4cf40ac9131084e1ffc60c959321f5001e2aa811702a6001c9aa9353224e02041b48126800f056489880072265056601081270172212a0a9d34f26c2511c9af41458aaa045c32c812309d22094a1788b3034606840cf8d651af607242c284cd02a6099c0a28197145e07d422f8159226d051608b85550346051426c815b044e45220a2c11721fa0514070415389d222cc6b28d7b0a2a045c2aa8825034216140d281a30b5e07240cf942f024602b40a98197145e07d422f815927123c848a680e304120d140f341598a2a13342d781c9044e0fbc159815b155a06047b8415382a64524230812682a7133426c84d724ea4554076c1810566089a06cc02f01fa3da40a492c101da097ca80829905660364ad2815326ae4d8c89a81a724a50366311815326ae4d8c06c937a82a7045c148885f2826049c8ab8197229d0526157839300ee073400a40ed85324b040a98159053a4d5c9b1913526f2008411884270292564c0764159a58218449ed819727d1054e14c815326ae4d8c9bd888b26f1054e14c8117258213a4412942f02a6049ca098159053213a44598553279605ac9f74153a2ce455c245914e8287019c3ee812681fb03f49a88f6907265814157844f0c520a6402881bb026e02140e392e5046e444485580170139021609b862901d239ec0a1823725be021496d4143a61e1e649854137a5c208dc98840fd855e03f403b92871ed20054b0a8393133503f6157814301fa096c0a595012b4a081c15983932c0a0296313829904b2058c03280a5100204dc2118f9f207a136491841379336054c26c923d068e04da0b1d2f525a6)) (q (ReplayFast.packedGroup 6 0x348eb400f819a0d3a000c0070002003c23c801d0c4e004c00a80e70771003e0008007002a047c08e8105001e004c12d801f0042097c8118011009e575c10980b701ba00941bf808f2a620ec43e886170fe2493c8f38049218d009600380110532097c08f811d0002096c970923123964b4c8888557011e0ec401690aa8043007c0008007002a047c082801304b6121c00e802100ea0a641ae8025005e00d403487db0faa2274425882100ca07ca017c075020a548c9299247084e025c60c82d921450096898913521f6109c2ab80a08043007400f80010c4e001c363801503a6004c243835d0c2e0084012807101f602da012c007090e004c08f80010c4e1b1c0e98025006a0474082800f04b61f443f8802f0c7a0a64b0180a304960834aeb808f0426037402490c0805f00d494f93450146092c106808f042600da010d1290c7a44ba00fc001000e005408f811d002601fc0108011009e12941dc801e8043047c082801d012200d40104025a49218f49b34015800e00040098015005e009201bd1e7218e041c1de87ce805f187430b804f2689009600a8037000e00040208013004a024401a847d00ea125a012c0070002010400983852836024401a803f08fa01d421380550c3a055200fd11124624b6401a823500ea037c8e5801f2a49004e0038001002611e431391d90096039c14c811d001e007412d8487016e00bc02980770052009409d81e123f647e409980f1084e08cc02b8f8907f60502029c627000e039c08f83c0805f189c00391d9053202dc073811f023a0e140178077004a0622017c6170c3649bcb3d927280270004003825b002a012c082811d023e014c12f95010022013c159829900b600bc05b822727aa004c8a9808f21b9016e05b806701b6009414a80b12861014e00080070096047c08e8015090e014c14c80b700e613a4a17805b03a20b9401484750b9e47ea02dc4e9285e189c379805b01de11aa039c007053204740398151016e01de0e884e880e7001c08f80c280b749ac2e791b880a7000408180148097139400a804b006a001c1c280210c2212d2010c0210285012e0038001008212e400a404180960a0201bcf6909220052017c10500a5005600e8001000e013c14b4001800e002c00a800100320474017834f006d00be0038001002a0064243801d005e0d74020402f800e00540008019003a00bc08f811d001e0e140208029004a053415091fb084e13ba020c02f002a00040038019003a0a64039811f020a029c09684b9084e221201fc02900424492000c279002a001c00c8015000200fc02d8006807f001c00583f125fa003497c833307890006003801500320054017803f000e0a64000861d09d2109ca17942b0a7a52740578296807f029c000401584f200bc02095010566188c01f8007053204542748291285e217ca098909052e032c00a861b0c225012020c03f000e010402dc00b069d0106017803f0c3a029c0bf812d1f0e0a6201fc02f000e002c2038041020a047408f800d053200ec12f86232a02401c159833d061600fa020c407005e001c020950101960acc14c81150522218c42f942f2826242431184d5002b01cc2ab8014808300bc003800b070a007401d93012606506c88a829900ea04540408557121a243c412942f0fc206840fa808d2b9d00fe1488863285e28bc99d930309de491201dc01d25f900de00692fc805f0a5c01b8007005e032c063402f852e00dc003800b092200ba01bc00700f6004401b803b0ad258fc0d7815c807709e40038f69006e004408f861d001604b41a780a7097200ec0bf4037800e002c00880c0805f007497a40198c46075a008c05b1ed1001e0088031005e00640038011110605c40924019800e00443148019005e220c472847e80330044003802f11060494008816d000e0064008402f880e00440668006802713a430b902724dd00460088013005e00dc00386230fd60e1a01bc0070c461fac10b402f8252004e0088007006e004c31187eb0249004e0088007006e004ca8082b30c461fac02d800f005e0a6425980f4805f003c97a84b32511004e00386230fd6016c0098299005e11fa009c0070026307431187eb2a020acc02d8105001e0a6425982910c9e026a01bc27900220264082800f015a00dc01f80411fe24df403a82990aa612cc2748825285e22cc0d081a31efa57a47ca80770919010601f8011006e02643088299005e4e3a01fc011006e0d3c01b8375000e00fc04c8146807f004c32195650132041402084a30c2204b43cd88b309d24aa201bc09902950046052803f00223da430e9069273600dc1c340a5802204ba01fc011025100de12f90232a0200dc0034011802209e201bc6c104721e0405282ef06e21bac35880368023001c14c80a9007e004405c80b5069502e61f480b58aa6046402084a327ae12341fd88af2ade3a8a054cf69002210ec97a403f80223da414c803f07e201cc2a98119015a13a41b39667104a50bc45981570342068c7be942d1f2a123462185850b5e0ff4810851503ce0d14071403f89364bd2008c011007e00bc14c40a58d8208e43c082ef04d500fe7b48491002100be039819680233da4003801d052e540415990230c46097c008825b2b4a0dc43d282e10d6650843c395370846095c29e8299016e023c7cf802e8023) (q (ReplayFast.packedGroup 5 0x6c00b80090066003c14c83250022007c0138021260e4c4c8e984290aa602640ab8043247600bc99240218012003c00b8299064a183c00fc033003a4b9c97284290aa6020ca2f80432466133433592f0802301ac01995ad113a007c3079307262610a4008855307120f7a00fd2e7086e4b9200dc017001200cc007801d05320c9400d902d25ce4b9421485530106517c0219233099a19ac0b2401b8012005c14c806b064a003c00d8f0900d600cc3079307216a10a41de801080374ba4856805f25c9005e004800f003a188c1c182972cf605ba00ad307262648ec993842909b251c2007c00f00520efc255800f8c3a0dcc00782788027133416488048023045ca97400f857a002408a958709d1002600d8009030d003603681ed08a61f5c01d824b2876188c32640098036210c00d8009053200c411b80888013003400d800f001201e4005808722f10026005807900120b040438093005a0a2404e400d8016006c007800d0022014400983f3064a002c0978009002a00841b6838104a6183c15c804502224bc200ac009024600549498223012a48fca7684cd031a1f7c21f8204802b0024314838104a6034c00f82b329163e741aa81ef09e248ec037860f0089004e00d800f00f9004600d8011002a00240188119006e009400b8003006a004a00bc02b023218a405d8017222d0056005801b03960052012c02522f500de8588025809a00d200bc063013e114a00ac01b07e6006c0088193002a0034091800b005600dc98b911d2526005c2048223104650eca26923f29da009201bc01b0022064c00a802b01ee07b200ac00b2166423c85b90a70aaa094ca49813101790046005801b001e462498e91232176004499a800900c1004600b802b007a4a62006c01b001a004402880092642002430780848023002c00d81bd002200c40268015006b04d42a8942f11660c7c1f24015801e006c008803107b60182008c6ad0016006c0de800f00220024018931122f6473c85880c90531004600581bd001a460c00890b7223a00ac145943b002a0a42017c18d06f20b240be401f80da3aa200dc34f04f2006c1e140158566005200dc02f001605c41e9806d0232007c00d802b007203e200fc02f00a2007a017c02f0012029a017c61d02ce18a407f852f109250ec49e802f291600243149535067e00540ea8611025a08048fb813d09e212e2017c00b05660a4408c8358804b04642aa8d6503320a42007c025001e02cc9684025804a061c012834e805b0214976811b2466590c943402580620094066808a804b0334068402180ba4ba200fc17108b9005631480ab2915004e02390b08023) (ReplayFast.packedGroup 3 0x14000800b059a000400588de800300040014005800e000e13c800f000658ec001800f22f1000e0018009001e0074126816e8007003c00b8439001e004400c8017001a00248168027000a000c00d908d0c1e016400a91d30026231a00dd08d038a0f5a00cc0171e12003c00b800d0046026416091a4801b005c007823d0012003c0064017801e004400492f304524b9c0068003002e4b9421488c703b2154426c92f107ca48cc1bc889d04961f8413840178012003c00892f3003a19041c180330c464a1c02292f128e6135c211812a801b00cc1cd800c80230024007801d0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33250 : (runProg 6 (evenMask 217) (s33250,get4 s33250 0) p33250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6653 := (m.poolC false [51, 53] [15] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h29 h50 h66 h67 h77 h82 h83 h85 h89 h98 h116
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s33250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R (R Z6548 u98 98) u116 116),(R u1 Z3 1)⟩,⟨(R u50 Z903 50),Z4775,(R Z7256 u98 98),(R u50 Z903 50)⟩,⟨Z1931,Z5198,(R Z7839 u116 116),Z1931⟩,⟨(R u113 Z2513 113),Z5652,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z250,Z3639,Z6714,Z250⟩,⟨(R u96 Z1241 96),Z4912,(R Z7386 u116 116),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),Z5331,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2815,(R Z5749 u29 29),Z2815,Z2815⟩⟩,⟨⟨Z404,Z3863,Z6930,Z404⟩,⟨(R u32 Z1530 32),(R Z5003 u29 29),(R Z7537 u82 82),(R u32 Z1530 32)⟩,⟨Z2232,Z5434,Z2232,Z2232⟩,⟨(R (R Z3025 u51 51) u57 57),Z5951,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4336,(R Z7090 u82 82),(R Z564 u67 67)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5091 u29 29),(R (R Z7735 u98 98) u116 116),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2359 48),Z5567,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3189,(R (R Z6293 u77 77) u82 82),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3445,Z6583,(R u1 Z41 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4806,Z7284,(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1976 u98 98),Z5231,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2613 113),Z5675,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3675,(R Z6765 u82 82),Z293⟩,⟨Z1330,Z4930,(R (R Z7441 u77 77) u89 89),Z1330⟩,⟨Z2135,Z5356,Z2135,Z2135⟩,⟨Z2837,Z5785,Z2837,Z2837⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z3881,(R Z6957 u82 82),(R (R Z455 u77 77) u89 89)⟩,⟨Z1570,Z5024,(R (R Z7553 u82 82) u116 116),Z1570⟩,⟨(R u48 Z2255 48),(R Z5458 u29 29),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3051,Z6067,Z3051,Z3051⟩⟩,⟨⟨(R Z643 u29 29),Z4564,Z7147,(R Z643 u29 29)⟩,⟨Z1783,Z5121,(R Z7752 u98 98),Z1783⟩,⟨Z2401,Z5589,Z2401,Z2401⟩,⟨Z3235,(R Z6336 u77 77),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z158,Z3514,Z6620,Z158⟩,⟨(R (R Z1143 u82 82) u85 85),Z4834,(R Z7317 u82 82),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2015,(R Z5261 u29 29),Z2015,Z2015⟩,⟨(R u113 Z2719 113),(R Z5715 u29 29),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z329,Z3719,(R Z6831 u89 89),Z329⟩,⟨(R u83 Z1394 83),Z4951,(R Z7467 u77 77),(R u83 Z1394 83)⟩,⟨(R Z2183 u98 98),Z5382,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u113 Z2924 113),Z5815,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z504,Z4052,(R Z6997 u98 98),Z504⟩,⟨(R u96 Z1607 96),Z5046,(R (R Z7690 u89 89) u98 98),(R u96 Z1607 96)⟩,⟨Z2302,Z5487,Z2302,Z2302⟩,⟨(R Z3104 u116 116),(R Z6146 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z719 u77 77),Z4720,(R (R Z7192 u77 77) u98 98),(R Z719 u77 77)⟩,⟨Z1828,(R Z5145 u29 29),(R Z7768 u98 98),Z1828⟩,⟨(R u112 Z2433 112),Z5608,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6378 u82 82) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z194,Z3559,(R Z6660 u116 116),Z194⟩,⟨(R Z1198 u85 85),Z4879,(R Z7359 u98 98),(R Z1198 u85 85)⟩,⟨(R u48 Z2035 48),Z5292,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2775,(R Z5733 u29 29),Z2775,Z2775⟩⟩,⟨⟨Z359,Z3824,Z6867,Z359⟩,⟨(R u96 Z1444 96),Z4977,(R (R Z7521 u82 82) u89 89),(R u96 Z1444 96)⟩,⟨Z2209,Z5404,Z2209,Z2209⟩,⟨Z2984,Z5842,Z2984,Z2984⟩⟩,⟨⟨Z534,Z4192,Z7027,Z534⟩,⟨(R u96 Z1643 96),Z5069,(R Z7710 u89 89),(R u96 Z1643 96)⟩,⟨Z2329,Z5518,Z2329,Z2329⟩,⟨Z3147,Z6221,Z3147,Z3147⟩⟩,⟨⟨(R Z774 u77 77),Z4751,(R Z7240 u89 89),(R Z774 u77 77)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5171,Z7801,(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2473 112),Z5629,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3328,(R Z6505 u89 89),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3424,(R Z6557 u98 98),(R u1 Z9 1)⟩,⟨(R u83 Z980 83),Z4789,(R Z7266 u116 116),(R u83 Z980 83)⟩,⟨Z1945,Z5205,Z7848,Z1945⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z5656 u29 29),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z263,Z3647,(R Z6725 u116 116),Z263⟩,⟨(R u96 Z1247 96),Z4916,(R (R Z7402 u77 77) u82 82),(R u96 Z1247 96)⟩,⟨Z2084,Z5339,Z2084,Z2084⟩,⟨Z2820,Z5760,Z2820,Z2820⟩⟩,⟨⟨(R u1 Z411 1),Z3869,(R Z6938 u77 77),(R u1 Z411 1)⟩,⟨(R u32 Z1534 32),(R Z5007 u29 29),(R Z7541 u82 82),(R u32 Z1534 32)⟩,⟨Z2237,Z5440,Z2237,Z2237⟩,⟨Z3030,(R Z5992 u98 98),Z3030,Z3030⟩⟩,⟨⟨Z590,(R Z4428 u29 29),(R Z7094 u82 82),Z590⟩,⟨(R u50 Z1724 50),Z5096,(R Z7739 u98 98),(R u50 Z1724 50)⟩,⟨(R u48 Z2363 48),Z5572,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3194,(R (R Z6312 u77 77) u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,Z6589,(R u1 Z45 1)⟩,⟨(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),Z4813,(R (R Z7293 u77 77) u82 82),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53)⟩,⟨Z1990,Z5237,Z1990,Z1990⟩,⟨(R u113 (R u83 Z2617 83) 113),Z5687,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3684,(R (R Z6787 u77 77) u116 116),(R Z298 u66 66)⟩,⟨(R (R Z1354 u82 82) u89 89),Z4934,(R (R (R Z7447 u77 77) u98 98) u116 116),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2145,(R Z5364 u29 29),Z2145,Z2145⟩,⟨Z2859,Z5794,Z2859,Z2859⟩⟩,⟨⟨Z472,Z3885,(R Z6984 u89 89),Z472⟩,⟨(R u32 Z1579 32),Z5030,(R Z7557 u82 82),(R u32 Z1579 32)⟩,⟨(R u112 Z2269 112),(R Z5463 u29 29),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3067,Z6088,Z3067,Z3067⟩⟩,⟨⟨Z677,Z4596,Z7171,Z677⟩,⟨Z1796,(R Z5127 u29 29),(R (R Z7756 u98 98) u116 116),Z1796⟩,⟨(R u48 Z2405 48),Z5596,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3250,(R Z6348 u77 77),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z162,Z3522,(R Z6631 u116 116),Z162⟩,⟨(R Z1147 u82 82),(R Z4854 u29 29),(R Z7345 u89 89),(R Z1147 u82 82)⟩,⟨Z2019,(R Z5265 u29 29),Z2019,Z2019⟩,⟨(R u50 Z2745 50),(R Z5719 u29 29),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z336,Z3739,(R Z6835 u89 89),Z336⟩,⟨(R u83 Z1406 83),Z4956,(R (R Z7477 u77 77) u116 116),(R u83 Z1406 83)⟩,⟨(R Z2187 u98 98),Z5389,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u113 Z2936 113),Z5819,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z510 u66 66),Z4084,Z7001,(R Z510 u66 66)⟩,⟨(R u32 Z1629 32),Z5056,(R (R Z7694 u89 89) u98 98),(R u32 Z1629 32)⟩,⟨Z2307,Z5492,Z2307,Z2307⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),Z6168,(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z724,Z4735,(R Z7200 u77 77),Z724⟩,⟨Z1840,Z5150,Z7773,Z1840⟩,⟨(R u112 Z2437 112),Z5612,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6388 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3566,Z6676,(R u1 Z201 1)⟩,⟨(R u32 Z1210 32),Z4889,Z7369,(R u32 Z1210 32)⟩,⟨(R u48 Z2045 48),Z5301,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2782 u114 114),(R Z5737 u29 29),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z374,Z3830,(R Z6891 u98 98),Z374⟩,⟨(R u96 Z1451 96),Z4982,(R (R (R Z7525 u82 82) u98 98) u116 116),(R u96 Z1451 96)⟩,⟨Z2214,Z5413,Z2214,Z2214⟩,⟨(R Z2993 u114 114),Z5852,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z541,(R Z4212 u29 29),(R Z7039 u82 82),Z541⟩,⟨(R u96 Z1647 96),Z5073,(R Z7714 u89 89),(R u96 Z1647 96)⟩,⟨Z2338,(R Z5538 u29 29),Z2338,Z2338⟩,⟨Z3155,(R Z6238 u82 82),Z3155,Z3155⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4757 u29 29),(R Z7244 u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1901,Z5176,(R Z7807 u116 116),Z1901⟩,⟨(R u112 Z2477 112),Z5633,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3337,(R Z6520 u89 89),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3432,(R Z6564 u98 98),(R u65 Z30 65)⟩,⟨(R u83 (R (R Z988 u67 67) u81 81) 83),Z4793,Z7271,(R u83 (R (R Z988 u67 67) u81 81) 83)⟩,⟨Z1954,Z5213,Z1954,Z1954⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z5660 u29 29),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z276,Z3658,(R Z6738 u98 98),Z276⟩,⟨(R (R (R Z1280 u17 17) u29 29) u57 57),Z4922,(R (R Z7406 u77 77) u82 82),(R (R (R Z1280 u17 17) u29 29) u57 57)⟩,⟨Z2110,Z5344,Z2110,Z2110⟩,⟨Z2827,Z5768,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z420 1),Z3873,(R (R Z6948 u82 82) u89 89),(R u1 Z420 1)⟩,⟨(R u96 Z1548 96),(R Z5011 u29 29),(R Z7545 u82 82),(R u96 Z1548 96)⟩,⟨Z2241,Z5445,Z2241,Z2241⟩,⟨Z3037,Z6029,Z3037,Z3037⟩⟩,⟨⟨Z612,Z4452,(R Z7130 u98 98),Z612⟩,⟨(R u50 Z1728 50),Z5107,(R Z7744 u98 98),(R u50 Z1728 50)⟩,⟨(R u112 Z2377 112),Z5579,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3207,(R Z6321 u77 77),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,Z6604,(R u1 Z99 1)⟩,⟨(R u21 Z1101 21),Z4825,(R (R Z7309 u82 82) u89 89),(R u21 Z1101 21)⟩,⟨Z1996,Z5244,Z1996,Z1996⟩,⟨Z2645,Z5700,Z2645,Z2645⟩⟩,⟨⟨Z309,Z3703,(R Z6798 u82 82),Z309⟩,⟨(R Z1359 u82 82),Z4938,(R (R Z7451 u77 77) u98 98),(R Z1359 u82 82)⟩,⟨Z2158,(R Z5372 u29 29),Z2158,Z2158⟩,⟨Z2869,Z5801,Z2869,Z2869⟩⟩,⟨⟨Z486,Z3984,(R Z6988 u89 89),Z486⟩,⟨(R u96 Z1599 96),Z5036,(R Z7561 u82 82),(R u96 Z1599 96)⟩,⟨(R u112 Z2279 112),Z5471,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3081,(R Z6112 u77 77),Z3081,Z3081⟩⟩,⟨⟨Z681,Z4620,(R Z7178 u98 98),Z681⟩,⟨(R Z1814 u67 67),Z5136,(R Z7760 u98 98),(R Z1814 u67 67)⟩,⟨(R u48 Z2409 48),(R Z5600 u29 29),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3255,(R (R Z6363 u82 82) u98 98),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z185,Z3531,Z6641,Z185⟩,⟨(R u21 Z1163 21),Z4860,(R Z7349 u89 89),(R u21 Z1163 21)⟩,⟨Z2024,Z5269,Z2024,Z2024⟩,⟨Z2749,(R Z5724 u29 29),Z2749,Z2749⟩⟩,⟨⟨Z346,Z3760,(R Z6840 u98 98),Z346⟩,⟨(R u32 Z1419 32),Z4961,(R (R Z7513 u82 82) u89 89),(R u32 Z1419 32)⟩,⟨Z2199,Z5393,Z2199,Z2199⟩,⟨Z2959,Z5826,Z2959,Z2959⟩⟩,⟨⟨Z518,Z4104,(R Z7010 u116 116),Z518⟩,⟨(R u32 Z1633 32),Z5060,(R (R Z7699 u89 89) u116 116),(R u32 Z1633 32)⟩,⟨Z2312,Z5498,Z2312,Z2312⟩,⟨Z3137,(R Z6195 u98 98),Z3137,Z3137⟩⟩,⟨⟨Z738,(R Z4740 u29 29),(R Z7208 u82 82),Z738⟩,⟨Z1853,Z5156,Z7780,Z1853⟩,⟨(R u48 Z2462 48),Z5618,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3319,(R Z6394 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3613,Z6688,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1218 32),Z4904,Z7373,(R u32 Z1218 32)⟩,⟨(R u112 Z2058 112),Z5317,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2787,(R Z5741 u29 29),Z2787,Z2787⟩⟩,⟨⟨Z380,Z3854,(R Z6907 u98 98),Z380⟩,⟨(R u96 Z1458 96),Z4989,(R (R Z7529 u82 82) u98 98),(R u96 Z1458 96)⟩,⟨Z2223,Z5422,Z2223,Z2223⟩,⟨(R Z2998 u114 114),Z5862,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z548,Z4232,(R Z7062 u116 116),Z548⟩,⟨(R u96 Z1651 96),Z5079,(R (R Z7719 u89 89) u116 116),(R u96 Z1651 96)⟩,⟨(R Z2345 u77 77),Z5544,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3164,Z6259,Z3164,Z3164⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4762,(R Z7248 u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1918,Z5182,(R Z7820 u116 116),Z1918⟩,⟨(R u112 Z2481 112),Z5638,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3352,(R Z6535 u98 98),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3437,Z6572,(R u1 Z37 1)⟩,⟨(R Z1014 u19 19),Z4800,Z7276,(R Z1014 u19 19)⟩,⟨Z1966,Z5221,Z1966,Z1966⟩,⟨(R u50 (R u49 Z2530 49) 50),Z5670,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z283,Z3666,Z6755,Z283⟩,⟨Z1317,(R Z4926 u29 29),(R (R Z7410 u77 77) u82 82),Z1317⟩,⟨Z2130,Z5351,Z2130,Z2130⟩,⟨Z2833,Z5775,Z2833,Z2833⟩⟩,⟨⟨(R u1 Z426 1),Z3877,(R Z6952 u82 82),(R u1 Z426 1)⟩,⟨(R u96 Z1558 96),Z5016,(R Z7549 u82 82),(R u96 Z1558 96)⟩,⟨(R u48 Z2248 48),(R Z5454 u29 29),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3044,(R Z6041 u77 77),Z3044,Z3044⟩⟩,⟨⟨Z617,(R Z4528 u29 29),(R Z7135 u98 98),Z617⟩,⟨(R Z1734 u33 33),(R Z5116 u29 29),(R (R Z7748 u98 98) u116 116),(R Z1734 u33 33)⟩,⟨(R u112 Z2387 112),Z5585,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3222,(R (R Z6328 u77 77) u116 116),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z148,Z3508,Z6612,Z148⟩,⟨Z1121,Z4830,(R Z7313 u82 82),Z1121⟩,⟨Z2004,Z5256,Z2004,Z2004⟩,⟨(R u113 Z2708 113),(R Z5710 u29 29),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z321,Z3710,(R Z6804 u82 82),Z321⟩,⟨Z1373,Z4943,(R (R Z7455 u77 77) u116 116),Z1373⟩,⟨Z2166,Z5376,Z2166,Z2166⟩,⟨Z2890,Z5807,Z2890,Z2890⟩⟩,⟨⟨Z495,(R Z4008 u29 29),(R Z6993 u98 98),Z495⟩,⟨(R u96 Z1603 96),Z5041,(R Z7565 u82 82),(R u96 Z1603 96)⟩,⟨(R u112 Z2286 112),Z5475,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3099 u116 116),(R Z6132 u98 98),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z715,Z4672,Z7184,Z715⟩,⟨Z1819,(R Z5141 u29 29),(R Z7764 u98 98),Z1819⟩,⟨(R u112 Z2429 112),(R Z5604 u29 29),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3261,(R Z6372 u82 82),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3542,(R Z6653 u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨(R u83 Z1181 83),Z4867,(R Z7355 u98 98),(R u83 Z1181 83)⟩,⟨Z2028,Z5273,Z2028,Z2028⟩,⟨Z2754,(R Z5729 u29 29),Z2754,Z2754⟩⟩,⟨⟨(R Z351 u67 67),Z3764,Z6849,(R Z351 u67 67)⟩,⟨(R u32 Z1426 32),(R Z4968 u29 29),(R (R Z7517 u82 82) u89 89),(R u32 Z1426 32)⟩,⟨Z2204,Z5398,Z2204,Z2204⟩,⟨Z2973,Z5837,Z2973,Z2973⟩⟩,⟨⟨Z530,(R Z4148 u29 29),Z7017,Z530⟩,⟨(R u32 Z1638 32),Z5065,(R Z7705 u89 89),(R u32 Z1638 32)⟩,⟨Z2316,Z5506,Z2316,Z2316⟩,⟨Z3143,Z6205,Z3143,Z3143⟩⟩,⟨⟨Z749,Z4744,(R Z7212 u82 82),Z749⟩,⟨(R (R Z1870 u98 98) u116 116),Z5163,(R Z7785 u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u48 Z2467 48),Z5624,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3324,(R (R Z6496 u89 89) u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3617,Z6700,(R u65 Z227 65)⟩,⟨(R u96 Z1232 96),Z4908,Z7379,(R u96 Z1232 96)⟩,⟨(R u112 Z2067 112),Z5321,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2807,(R Z5745 u29 29),Z2807,Z2807⟩⟩,⟨⟨Z391,Z3859,(R Z6918 u82 82),Z391⟩,⟨(R (R Z1516 u77 77) u85 85),Z4994,(R (R Z7533 u82 82) u116 116),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2228,Z5430,Z2228,Z2228⟩,⟨Z3018,Z5870,Z3018,Z3018⟩⟩,⟨⟨(R Z559 u67 67),Z4280,(R (R Z7085 u82 82) u98 98),(R Z559 u67 67)⟩,⟨(R u96 Z1655 96),Z5083,(R Z7729 u89 89),(R u96 Z1655 96)⟩,⟨(R u48 Z2349 48),Z5562,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3180,(R Z6272 u116 116),Z3180,Z3180⟩⟩,⟨⟨Z895,Z4769,(R Z7252 u98 98),Z895⟩,⟨Z1923,Z5193,(R Z7833 u116 116),Z1923⟩,⟨(R u112 Z2485 112),Z5645,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3388,(R Z6543 u98 98),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,(R Z6549 u98 98),(R u1 Z4 1)⟩,⟨(R u83 Z967 83),Z4777,Z7258,(R u83 Z967 83)⟩,⟨Z1934,Z5199,(R Z7840 u116 116),Z1934⟩,⟨(R u113 Z2515 113),(R Z5653 u29 29),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z259,Z3641,(R Z6717 u82 82),Z259⟩,⟨(R u96 Z1242 96),Z4913,Z7391,(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),Z5332,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2816,(R Z5750 u29 29),Z2816,Z2816⟩⟩,⟨⟨Z405,Z3864,(R (R Z6932 u77 77) u82 82),Z405⟩,⟨(R u32 Z1531 32),(R Z5004 u29 29),(R Z7538 u82 82),(R u32 Z1531 32)⟩,⟨Z2233,Z5436,Z2233,Z2233⟩,⟨Z3026,(R Z5973 u82 82),Z3026,Z3026⟩⟩,⟨⟨Z565,Z4344,(R Z7091 u82 82),Z565⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5092,(R Z7736 u98 98),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2360 48),Z5569,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3190,(R (R Z6294 u77 77) u82 82),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3446,Z6584,(R u1 Z42 1)⟩,⟨(R u21 Z1045 21),Z4807,Z7285,(R u21 Z1045 21)⟩,⟨Z1977,Z5233,Z1977,Z1977⟩,⟨(R u113 (R u83 Z2614 83) 113),Z5678,(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3677,(R Z6768 u89 89),(R Z294 u66 66)⟩,⟨Z1332,Z4931,(R (R Z7444 u77 77) u98 98),Z1332⟩,⟨Z2136,Z5357,Z2136,Z2136⟩,⟨Z2838,Z5787,Z2838,Z2838⟩⟩,⟨⟨Z459,Z3882,(R Z6958 u82 82),Z459⟩,⟨Z1572,Z5027,(R (R Z7554 u82 82) u116 116),Z1572⟩,⟨(R u48 Z2259 48),(R Z5459 u29 29),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3052,Z6068,Z3052,Z3052⟩⟩,⟨⟨(R Z644 u29 29),Z4568,Z7155,(R Z644 u29 29)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5122,(R Z7753 u98 98),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2402 48),Z5590,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3236,(R Z6337 u77 77),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z159,Z3515,Z6624,Z159⟩,⟨(R (R Z1144 u82 82) u85 85),Z4837,(R Z7318 u82 82),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2016,(R Z5262 u29 29),Z2016,Z2016⟩,⟨(R u113 Z2724 113),(R Z5716 u29 29),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z330,Z3721,(R Z6832 u89 89),Z330⟩,⟨(R u83 Z1395 83),Z4953,(R (R Z7468 u77 77) u116 116),(R u83 Z1395 83)⟩,⟨(R Z2184 u98 98),Z5383,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u113 Z2927 113),Z5816,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z506 u66 66),Z4056,(R Z6998 u98 98),(R Z506 u66 66)⟩,⟨(R u96 Z1608 96),Z5049,(R (R (R Z7691 u89 89) u98 98) u116 116),(R u96 Z1608 96)⟩,⟨Z2304,Z5488,Z2304,Z2304⟩,⟨Z3105,(R Z6148 u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z720 u77 77),Z4732,(R (R Z7196 u77 77) u116 116),(R Z720 u77 77)⟩,⟨Z1830,(R Z5146 u29 29),Z7769,Z1830⟩,⟨(R u112 Z2434 112),Z5609,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6380 u82 82) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3560,(R Z6668 u116 116),(R u1 Z195 1)⟩,⟨Z1201,Z4883,(R Z7360 u98 98),Z1201⟩,⟨(R u48 Z2038 48),Z5293,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2776,(R Z5734 u29 29),Z2776,Z2776⟩⟩,⟨⟨Z360,Z3825,Z6868,Z360⟩,⟨(R u96 Z1445 96),Z4979,(R (R Z7522 u82 82) u98 98),(R u96 Z1445 96)⟩,⟨Z2210,Z5406,Z2210,Z2210⟩,⟨Z2985,Z5845,Z2985,Z2985⟩⟩,⟨⟨Z536,Z4196,Z7029,Z536⟩,⟨(R u96 Z1644 96),Z5070,(R Z7711 u89 89),(R u96 Z1644 96)⟩,⟨Z2332,Z5520,Z2332,Z2332⟩,⟨Z3152,Z6230,Z3152,Z3152⟩⟩,⟨⟨Z775,Z4752,(R Z7241 u89 89),Z775⟩,⟨(R (R Z1896 u33 33) u53 53),Z5172,(R Z7803 u116 116),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2474 112),Z5630,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3331,(R Z6508 u89 89),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3425,(R Z6558 u98 98),(R u1 Z12 1)⟩,⟨(R u83 (R Z984 u81 81) 83),Z4790,Z7267,(R u83 (R Z984 u81 81) 83)⟩,⟨Z1948,Z5208,Z7851,Z1948⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z5657 u29 29),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩⟩,⟨⟨Z264,Z3649,Z6728,Z264⟩,⟨(R (R Z1275 u17 17) u29 29),Z4919,(R (R Z7403 u77 77) u82 82),(R (R Z1275 u17 17) u29 29)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5340,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2821,Z5761,Z2821,Z2821⟩⟩,⟨⟨(R u1 Z414 1),Z3870,(R Z6939 u77 77),(R u1 Z414 1)⟩,⟨(R u32 Z1535 32),(R Z5008 u29 29),(R Z7542 u82 82),(R u32 Z1535 32)⟩,⟨Z2238,Z5441,Z2238,Z2238⟩,⟨Z3031,Z5996,Z3031,Z3031⟩⟩,⟨⟨Z591,Z4432,(R (R Z7118 u89 89) u98 98),Z591⟩,⟨Z1725,Z5097,(R Z7740 u98 98),Z1725⟩,⟨(R u48 Z2364 48),Z5575,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3201,(R Z6313 u77 77),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z6596,(R u1 Z89 1)⟩,⟨Z1095,Z4816,(R (R Z7297 u77 77) u98 98),Z1095⟩,⟨Z1992,Z5240,Z1992,Z1992⟩,⟨(R u50 Z2639 50),Z5691,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨(R Z299 u66 66),Z3688,(R (R Z6795 u82 82) u89 89),(R Z299 u66 66)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4935,(R (R Z7448 u77 77) u98 98),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2146,(R Z5365 u29 29),Z2146,Z2146⟩,⟨Z2864,Z5796,Z2864,Z2864⟩⟩,⟨⟨Z475,Z3886,(R Z6985 u89 89),Z475⟩,⟨(R u32 Z1580 32),Z5032,(R Z7558 u82 82),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z5464,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,Z6096,Z3075,Z3075⟩⟩,⟨⟨Z678,Z4600,(R Z7173 u77 77),Z678⟩,⟨Z1808,Z5128,(R (R Z7757 u98 98) u116 116),Z1808⟩,⟨(R u48 Z2406 48),Z5597,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3251,(R (R Z6360 u82 82) u89 89),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z164,Z3524,(R Z6632 u116 116),Z164⟩,⟨Z1148,(R Z4855 u29 29),(R Z7346 u89 89),Z1148⟩,⟨Z2020,(R Z5266 u29 29),Z2020,Z2020⟩,⟨(R u50 Z2746 50),(R Z5720 u29 29),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z340,Z3756,(R Z6837 u89 89),Z340⟩,⟨(R Z1409 u89 89),Z4957,(R Z7481 u77 77),(R Z1409 u89 89)⟩,⟨(R Z2188 u98 98),Z5390,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2942 u89 89),Z5820,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z511 u66 66),Z4088,Z7004,(R Z511 u66 66)⟩,⟨(R u32 Z1630 32),Z5057,(R (R Z7695 u89 89) u98 98),(R u32 Z1630 32)⟩,⟨Z2308,Z5493,Z2308,Z2308⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),(R Z6178 u82 82),(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z735,Z4736,(R (R Z7204 u82 82) u89 89),Z735⟩,⟨Z1843,Z5151,Z7775,Z1843⟩,⟨(R u48 Z2456 48),Z5613,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6390 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3569,Z6684,(R u1 Z205 1)⟩,⟨(R u32 Z1212 32),Z4892,Z7370,(R u32 Z1212 32)⟩,⟨(R u48 Z2047 48),Z5312,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2783 u114 114),(R Z5738 u29 29),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z377,Z3831,Z6893,Z377⟩,⟨(R u96 Z1452 96),Z4984,(R (R Z7526 u82 82) u98 98),(R u96 Z1452 96)⟩,⟨Z2217,Z5414,Z2217,Z2217⟩,⟨(R Z2994 u114 114),Z5853,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z542,Z4216,Z7048,Z542⟩,⟨(R u96 Z1648 96),Z5075,(R Z7715 u89 89),(R u96 Z1648 96)⟩,⟨Z2342,(R Z5540 u29 29),Z2342,Z2342⟩,⟨Z3156,(R Z6252 u89 89),Z3156,Z3156⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4758,(R Z7245 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1906,Z5177,Z7808,Z1906⟩,⟨(R u112 Z2478 112),Z5635,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3339,(R Z6525 u89 89),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3433,(R Z6566 u98 98),(R u65 Z32 65)⟩,⟨Z989,Z4797,(R Z7272 u116 116),Z989⟩,⟨Z1958,Z5214,Z1958,Z1958⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z5661 u29 29),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z277,Z3660,(R Z6750 u82 82),Z277⟩,⟨Z1307,Z4923,(R (R Z7407 u77 77) u82 82),Z1307⟩,⟨Z2113,Z5345,Z2113,Z2113⟩,⟨Z2828,Z5770,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z421 1),Z3874,(R (R Z6949 u82 82) u98 98),(R u1 Z421 1)⟩,⟨(R u96 Z1549 96),Z5013,(R (R Z7546 u82 82) u116 116),(R u96 Z1549 96)⟩,⟨Z2242,Z5447,Z2242,Z2242⟩,⟨Z3041,Z6032,Z3041,Z3041⟩⟩,⟨⟨Z613,Z4468,(R (R Z7131 u98 98) u116 116),Z613⟩,⟨(R u50 Z1729 50),Z5111,(R Z7745 u98 98),(R u50 Z1729 50)⟩,⟨(R u112 Z2378 112),Z5580,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3208,(R Z6323 u77 77),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R Z6606 u116 116),(R u1 Z101 1)⟩,⟨(R u21 Z1102 21),(R Z4827 u29 29),(R (R Z7310 u82 82) u98 98),(R u21 Z1102 21)⟩,⟨Z1998,(R Z5247 u29 29),Z1998,Z1998⟩,⟨Z2646,Z5704,Z2646,Z2646⟩⟩,⟨⟨Z310,Z3704,(R Z6799 u82 82),Z310⟩,⟨Z1360,Z4939,(R (R Z7452 u77 77) u98 98),Z1360⟩,⟨Z2159,Z5373,Z2159,Z2159⟩,⟨Z2870,Z5802,Z2870,Z2870⟩⟩,⟨⟨Z488,Z3988,(R Z6990 u89 89),Z488⟩,⟨(R u96 Z1600 96),Z5037,(R Z7562 u82 82),(R u96 Z1600 96)⟩,⟨(R u112 Z2280 112),Z5472,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3082,(R Z6113 u82 82),Z3082,Z3082⟩⟩,⟨⟨Z694,Z4652,Z7179,Z694⟩,⟨(R Z1815 u67 67),(R Z5138 u29 29),(R Z7761 u98 98),(R Z1815 u67 67)⟩,⟨(R u48 Z2410 48),(R Z5601 u29 29),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3258,(R (R Z6364 u82 82) u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z186,Z3533,Z6644,Z186⟩,⟨(R u21 Z1164 21),Z4861,(R Z7352 u89 89),(R u21 Z1164 21)⟩,⟨Z2025,Z5270,Z2025,Z2025⟩,⟨Z2750,(R Z5725 u29 29),Z2750,Z2750⟩⟩,⟨⟨(R Z347 u67 67),Z3761,(R Z6841 u98 98),(R Z347 u67 67)⟩,⟨(R u32 Z1420 32),Z4964,(R (R Z7514 u82 82) u89 89),(R u32 Z1420 32)⟩,⟨Z2201,Z5395,Z2201,Z2201⟩,⟨Z2962,Z5829,Z2962,Z2962⟩⟩,⟨⟨Z519,Z4116,Z7011,Z519⟩,⟨(R u32 Z1634 32),(R Z5062 u29 29),(R Z7701 u89 89),(R u32 Z1634 32)⟩,⟨Z2313,Z5501,Z2313,Z2313⟩,⟨Z3138,Z6197,Z3138,Z3138⟩⟩,⟨⟨Z739,Z4741,(R (R Z7209 u82 82) u116 116),Z739⟩,⟨(R (R Z1865 u98 98) u116 116),Z5158,Z7781,(R (R Z1865 u98 98) u116 116)⟩,⟨(R u48 Z2463 48),Z5619,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3320,(R Z6395 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3614,Z6692,(R u1 Z212 1)⟩,⟨(R u32 Z1219 32),Z4905,Z7374,(R u32 Z1219 32)⟩,⟨(R u112 Z2061 112),Z5318,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2795,(R Z5742 u29 29),Z2795,Z2795⟩⟩,⟨⟨Z383,Z3855,Z6910,Z383⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4990,(R (R Z7530 u82 82) u98 98),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2224,Z5423,Z2224,Z2224⟩,⟨Z2999,Z5865,Z2999,Z2999⟩⟩,⟨⟨Z550,Z4236,(R (R Z7068 u77 77) u82 82),Z550⟩,⟨(R u96 Z1652 96),Z5080,(R (R Z7720 u89 89) u116 116),(R u96 Z1652 96)⟩,⟨(R Z2346 u77 77),Z5547,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3165,Z6265,Z3165,Z3165⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4763,(R Z7249 u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1919,Z5186,(R Z7822 u116 116),Z1919⟩,⟨(R u112 Z2482 112),Z5641,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3384,(R Z6536 u98 98),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3439,Z6573,(R u1 Z38 1)⟩,⟨Z1015,(R Z4802 u29 29),Z7277,Z1015⟩,⟨(R Z1971 u98 98),(R Z5224 u29 29),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z5671,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z287,Z3668,Z6756,Z287⟩,⟨Z1321,Z4927,(R (R (R Z7434 u77 77) u89 89) u98 98),Z1321⟩,⟨Z2131,(R Z5352 u29 29),Z2131,Z2131⟩,⟨Z2834,Z5777,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R (R Z6953 u82 82) u116 116),(R u65 Z434 65)⟩,⟨(R u96 Z1559 96),Z5017,(R Z7550 u82 82),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),(R Z5455 u29 29),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3046,(R Z6044 u77 77),Z3046,Z3046⟩⟩,⟨⟨Z622,(R Z4536 u29 29),(R Z7136 u98 98),Z622⟩,⟨Z1765,Z5117,(R Z7749 u98 98),Z1765⟩,⟨(R u112 Z2388 112),Z5586,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3224,(R Z6329 u77 77),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z152,Z3509,Z6613,Z152⟩,⟨Z1137,Z4831,(R (R Z7314 u82 82) u116 116),Z1137⟩,⟨Z2006,(R Z5258 u29 29),Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z5711 u29 29),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z323,Z3713,(R Z6805 u82 82),Z323⟩,⟨Z1376,Z4944,(R Z7460 u77 77),Z1376⟩,⟨Z2168,Z5378,Z2168,Z2168⟩,⟨(R Z2891 u116 116),Z5809,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z497,Z4024,(R Z6994 u98 98),Z497⟩,⟨(R u96 Z1604 96),Z5042,(R Z7566 u82 82),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),Z5476,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3100 u116 116),Z6133,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z716,Z4688,Z7186,Z716⟩,⟨Z1821,(R Z5142 u29 29),(R Z7765 u98 98),Z1821⟩,⟨(R u112 Z2430 112),(R Z5605 u29 29),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3262,(R Z6373 u82 82),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3543,(R Z6656 u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨(R u83 Z1191 83),Z4871,(R (R Z7356 u98 98) u116 116),(R u83 Z1191 83)⟩,⟨Z2029,Z5274,Z2029,Z2029⟩,⟨Z2762,(R Z5730 u29 29),Z2762,Z2762⟩⟩,⟨⟨(R Z352 u67 67),Z3820,(R Z6857 u116 116),(R Z352 u67 67)⟩,⟨(R u32 Z1430 32),Z4969,(R (R Z7518 u82 82) u89 89),(R u32 Z1430 32)⟩,⟨Z2205,Z5401,Z2205,Z2205⟩,⟨Z2975,Z5838,Z2975,Z2975⟩⟩,⟨⟨Z531,Z4152,Z7018,Z531⟩,⟨(R u32 Z1639 32),Z5066,(R (R Z7706 u89 89) u116 116),(R u32 Z1639 32)⟩,⟨Z2317,Z5508,Z2317,Z2317⟩,⟨Z3144,Z6207,Z3144,Z3144⟩⟩,⟨⟨(R Z771 u77 77),Z4745,(R Z7213 u82 82),(R Z771 u77 77)⟩,⟨Z1871,Z5164,(R Z7786 u116 116),Z1871⟩,⟨(R u48 Z2469 48),Z5625,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3325,(R Z6497 u89 89),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3618,Z6701,(R u65 Z233 65)⟩,⟨(R u96 Z1235 96),Z4909,Z7382,(R u96 Z1235 96)⟩,⟨(R u112 Z2070 112),Z5326,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z5746 u29 29),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z392,Z3860,(R Z6921 u89 89),Z392⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4995,(R Z7534 u82 82),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2229,Z5431,Z2229,Z2229⟩,⟨(R (R Z3020 u51 51) u57 57),Z5871,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z560 u67 67),Z4288,(R Z7087 u82 82),(R Z560 u67 67)⟩,⟨(R u96 Z1656 96),Z5086,(R Z7732 u89 89),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),Z5563,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3181,Z6274,Z3181,Z3181⟩⟩,⟨⟨Z900,Z4771,(R Z7253 u98 98),Z900⟩,⟨Z1924,Z5195,(R Z7834 u116 116),Z1924⟩,⟨(R u112 Z2487 112),Z5646,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3392,(R Z6544 u98 98),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,(R Z6552 u98 98),(R u1 Z5 1)⟩,⟨(R u83 Z969 83),Z4782,Z7262,(R u83 Z969 83)⟩,⟨Z1937,Z5201,(R Z7841 u116 116),Z1937⟩,⟨(R u113 Z2516 113),(R Z5654 u29 29),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z261,Z3644,(R Z6721 u98 98),Z261⟩,⟨(R u96 Z1244 96),Z4914,(R (R (R Z7400 u77 77) u82 82) u89 89),(R u96 Z1244 96)⟩,⟨Z2079,Z5333,Z2079,Z2079⟩,⟨Z2818,(R Z5751 u29 29),Z2818,Z2818⟩⟩,⟨⟨Z406,Z3866,(R (R Z6935 u77 77) u89 89),Z406⟩,⟨(R u32 Z1532 32),(R Z5005 u29 29),(R Z7539 u82 82),(R u32 Z1532 32)⟩,⟨Z2235,Z5437,Z2235,Z2235⟩,⟨Z3028,(R Z5975 u82 82),Z3028,Z3028⟩⟩,⟨⟨Z567,Z4352,(R Z7092 u82 82),Z567⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5093,(R Z7737 u98 98),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2361 48),Z5570,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3191,(R (R Z6309 u77 77) u98 98),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3447,Z6585,(R u1 Z43 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4811,Z7286,(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1981,Z5235,Z1981,Z1981⟩,⟨(R u113 Z2615 113),Z5680,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u66 66),Z3680,(R Z6769 u98 98),(R Z295 u66 66)⟩,⟨Z1333,Z4932,(R (R Z7445 u77 77) u98 98),Z1333⟩,⟨Z2141,Z5362,Z2141,Z2141⟩,⟨Z2839,Z5788,Z2839,Z2839⟩⟩,⟨⟨Z460,Z3883,(R (R Z6982 u89 89) u98 98),Z460⟩,⟨(R u32 Z1577 32),Z5028,(R (R Z7555 u82 82) u116 116),(R u32 Z1577 32)⟩,⟨(R u48 Z2260 48),(R Z5460 u29 29),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3054,Z6081,Z3054,Z3054⟩⟩,⟨⟨Z671,Z4584,(R Z7158 u116 116),Z671⟩,⟨(R (R Z1789 u33 33) u51 51),Z5125,(R (R Z7754 u98 98) u116 116),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2403 48),Z5591,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3248,(R Z6340 u77 77),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z160,Z3519,Z6628,Z160⟩,⟨(R Z1145 u85 85),(R Z4850 u29 29),(R Z7319 u82 82),(R Z1145 u85 85)⟩,⟨Z2017,(R Z5263 u29 29),Z2017,Z2017⟩,⟨(R Z2731 u85 85),(R Z5717 u29 29),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z334,Z3724,(R (R Z6833 u89 89) u116 116),Z334⟩,⟨(R u83 Z1403 83),Z4954,(R Z7471 u77 77),(R u83 Z1403 83)⟩,⟨Z2185,Z5384,Z2185,Z2185⟩,⟨(R u113 Z2930 113),Z5817,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z507 u66 66),Z4064,(R Z6999 u98 98),(R Z507 u66 66)⟩,⟨(R u32 Z1627 32),Z5050,(R (R Z7692 u89 89) u98 98),(R u32 Z1627 32)⟩,⟨Z2305,Z5489,Z2305,Z2305⟩,⟨Z3108,Z6152,Z3108,Z3108⟩⟩,⟨⟨(R Z721 u77 77),Z4733,(R Z7197 u77 77),(R Z721 u77 77)⟩,⟨Z1831,(R Z5147 u29 29),(R Z7770 u116 116),Z1831⟩,⟨(R u112 Z2435 112),Z5610,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6381 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3561,(R Z6670 u116 116),(R u1 Z199 1)⟩,⟨(R u32 Z1203 32),Z4884,(R Z7361 u98 98),(R u32 Z1203 32)⟩,⟨(R u48 Z2039 48),Z5297,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2780,(R Z5735 u29 29),Z2780,Z2780⟩⟩,⟨⟨Z366,Z3828,(R Z6872 u116 116),Z366⟩,⟨(R u96 Z1446 96),(R Z4980 u29 29),(R (R Z7523 u82 82) u98 98),(R u96 Z1446 96)⟩,⟨Z2211,Z5407,Z2211,Z2211⟩,⟨Z2988,Z5846,Z2988,Z2988⟩⟩,⟨⟨Z538,Z4200,Z7030,Z538⟩,⟨(R u96 Z1645 96),Z5071,(R (R Z7712 u89 89) u116 116),(R u96 Z1645 96)⟩,⟨Z2333,(R Z5534 u29 29),Z2333,Z2333⟩,⟨Z3153,(R Z6236 u77 77),Z3153,Z3153⟩⟩,⟨⟨Z777,Z4754,(R (R Z7242 u89 89) u116 116),Z777⟩,⟨(R (R Z1897 u33 33) u53 53),Z5173,(R Z7805 u116 116),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2475 112),Z5631,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3333,(R (R Z6512 u89 89) u116 116),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3427,(R Z6560 u98 98),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u83 (R (R Z985 u67 67) u81 81) 83),Z4791,Z7268,(R u83 (R (R Z985 u67 67) u81 81) 83)⟩,⟨Z1950,(R Z5211 u29 29),Z1950,Z1950⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z5658 u29 29),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z267,Z3651,Z6730,Z267⟩,⟨(R (R Z1278 u17 17) u57 57),Z4920,(R (R Z7404 u77 77) u82 82),(R (R Z1278 u17 17) u57 57)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5342,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2822,Z5764,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z415 1),Z3871,(R Z6941 u77 77),(R u1 Z415 1)⟩,⟨(R u96 Z1546 96),(R Z5009 u29 29),(R Z7543 u82 82),(R u96 Z1546 96)⟩,⟨Z2239,Z5442,Z2239,Z2239⟩,⟨Z3032,(R Z6008 u116 116),Z3032,Z3032⟩⟩,⟨⟨Z593,Z4436,(R (R Z7122 u89 89) u116 116),Z593⟩,⟨(R u50 Z1726 50),Z5101,(R Z7741 u98 98),(R u50 Z1726 50)⟩,⟨(R u112 Z2375 112),Z5577,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3202,(R Z6317 u77 77),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,Z6602,(R u1 Z90 1)⟩,⟨(R u21 Z1096 21),Z4818,(R (R Z7301 u77 77) u116 116),(R u21 Z1096 21)⟩,⟨Z1993,Z5241,Z1993,Z1993⟩,⟨(R u50 Z2641 50),Z5692,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z300,Z3699,(R (R Z6796 u82 82) u98 98),Z300⟩,⟨(R (R Z1357 u82 82) u89 89),Z4936,(R (R Z7449 u77 77) u98 98),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2156,(R Z5368 u29 29),Z2156,Z2156⟩,⟨Z2865,Z5797,Z2865,Z2865⟩⟩,⟨⟨Z478,Z3976,(R (R Z6986 u89 89) u116 116),Z478⟩,⟨(R u32 Z1581 32),Z5034,(R Z7559 u82 82),(R u32 Z1581 32)⟩,⟨(R u112 Z2274 112),Z5466,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3077,Z6098,Z3077,Z3077⟩⟩,⟨⟨Z679,Z4604,(R Z7174 u82 82),Z679⟩,⟨Z1812,Z5129,(R (R Z7758 u98 98) u116 116),Z1812⟩,⟨(R u48 Z2407 48),(R Z5598 u29 29),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3252,(R (R Z6361 u82 82) u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z165,Z3525,Z6636,Z165⟩,⟨(R u21 Z1151 21),(R Z4856 u29 29),(R (R Z7347 u89 89) u116 116),(R u21 Z1151 21)⟩,⟨Z2021,(R Z5267 u29 29),Z2021,Z2021⟩,⟨(R u50 Z2747 50),(R Z5721 u29 29),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z341,Z3758,(R Z6838 u89 89),Z341⟩,⟨Z1413,Z4959,(R Z7485 u77 77),Z1413⟩,⟨Z2189,Z5391,Z2189,Z2189⟩,⟨Z2946,Z5821,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4092,Z7005,Z512⟩,⟨(R u32 Z1631 32),Z5058,(R (R Z7696 u89 89) u98 98),(R u32 Z1631 32)⟩,⟨Z2310,Z5494,Z2310,Z2310⟩,⟨Z3132,(R Z6180 u82 82),Z3132,Z3132⟩⟩,⟨⟨Z736,Z4737,(R (R Z7205 u82 82) u98 98),Z736⟩,⟨Z1844,Z5153,(R Z7776 u116 116),Z1844⟩,⟨(R u48 Z2458 48),Z5615,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6392 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3575,Z6685,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1215 32),Z4899,(R Z7371 u116 116),(R u32 Z1215 32)⟩,⟨(R u48 Z2048 48),Z5314,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2785 u114 114),(R Z5739 u29 29),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z378,Z3832,Z6896,Z378⟩,⟨(R u96 Z1456 96),Z4985,(R (R Z7527 u82 82) u98 98),(R u96 Z1456 96)⟩,⟨Z2218,(R Z5420 u29 29),Z2218,Z2218⟩,⟨(R Z2996 u114 114),Z5855,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z544,Z4220,(R Z7054 u82 82),Z544⟩,⟨(R u96 Z1649 96),(R Z5077 u29 29),(R Z7717 u89 89),(R u96 Z1649 96)⟩,⟨(R Z2343 u77 77),(R Z5541 u29 29),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3157,(R Z6253 u98 98),Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4760,(R Z7246 u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1907,Z5179,Z7811,Z1907⟩,⟨(R u112 Z2479 112),Z5636,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3341,(R Z6528 u89 89),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3434,(R Z6568 u98 98),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1002,Z4798,Z7274,Z1002⟩,⟨Z1959,Z5215,Z1959,Z1959⟩,⟨(R u50 (R u49 Z2528 49) 50),Z5665,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨Z281,Z3663,(R Z6753 u89 89),Z281⟩,⟨Z1315,Z4924,(R (R Z7408 u77 77) u82 82),Z1315⟩,⟨Z2116,Z5346,Z2116,Z2116⟩,⟨Z2830,Z5772,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z423 1),Z3875,(R Z6950 u82 82),(R u1 Z423 1)⟩,⟨(R u96 Z1556 96),Z5014,(R Z7547 u82 82),(R u96 Z1556 96)⟩,⟨(R u48 Z2243 48),Z5448,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3042,Z6034,Z3042,Z3042⟩⟩,⟨⟨Z614,(R Z4516 u29 29),(R Z7132 u98 98),Z614⟩,⟨(R u50 Z1731 50),Z5114,(R Z7746 u98 98),(R u50 Z1731 50)⟩,⟨(R u112 Z2385 112),Z5582,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3210,(R Z6324 u77 77),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,(R Z6608 u116 116),(R u1 Z103 1)⟩,⟨(R u21 Z1105 21),Z4828,(R Z7311 u82 82),(R u21 Z1105 21)⟩,⟨Z1999,Z5248,Z1999,Z1999⟩,⟨Z2647,Z5706,Z2647,Z2647⟩⟩,⟨⟨Z318,Z3706,(R (R Z6800 u82 82) u116 116),Z318⟩,⟨Z1363,Z4940,(R Z7453 u77 77),Z1363⟩,⟨Z2162,Z5374,Z2162,Z2162⟩,⟨Z2876,Z5805,Z2876,Z2876⟩⟩,⟨⟨Z489,Z3992,(R Z6991 u89 89),Z489⟩,⟨(R u96 Z1601 96),Z5038,(R Z7563 u82 82),(R u96 Z1601 96)⟩,⟨(R u112 Z2281 112),Z5473,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3088,(R Z6129 u98 98),Z3088,Z3088⟩⟩,⟨⟨Z697,Z4656,Z7180,Z697⟩,⟨(R Z1817 u67 67),(R Z5139 u29 29),(R Z7762 u98 98),(R Z1817 u67 67)⟩,⟨(R u48 Z2411 48),(R Z5602 u29 29),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3259,(R Z6365 u82 82),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z187,Z3536,Z6648,Z187⟩,⟨(R Z1173 u19 19),Z4862,(R Z7353 u98 98),(R Z1173 u19 19)⟩,⟨Z2026,Z5271,Z2026,Z2026⟩,⟨(R u50 Z2752 50),(R Z5727 u29 29),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨(R Z348 u67 67),Z3762,(R (R Z6842 u98 98) u116 116),(R Z348 u67 67)⟩,⟨(R u32 Z1424 32),Z4965,(R (R Z7515 u82 82) u89 89),(R u32 Z1424 32)⟩,⟨Z2202,Z5396,Z2202,Z2202⟩,⟨(R u50 Z2964 50),Z5830,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z522,Z4120,Z7014,Z522⟩,⟨(R u32 Z1636 32),Z5063,(R Z7703 u89 89),(R u32 Z1636 32)⟩,⟨Z2314,Z5502,Z2314,Z2314⟩,⟨Z3139,Z6202,Z3139,Z3139⟩⟩,⟨⟨Z740,Z4742,(R Z7210 u82 82),Z740⟩,⟨(R Z1866 u98 98),Z5159,(R Z7782 u116 116),(R Z1866 u98 98)⟩,⟨(R u48 Z2464 48),Z5620,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3321,(R Z6398 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3615,Z6697,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1221 32),Z4906,Z7375,(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z5319,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2796,(R Z5743 u29 29),Z2796,Z2796⟩⟩,⟨⟨Z385,Z3857,Z6912,Z385⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z4991 u29 29),(R Z7531 u82 82),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2226,Z5427,Z2226,Z2226⟩,⟨Z3005,Z5868,Z3005,Z3005⟩⟩,⟨⟨Z554,Z4248,(R (R Z7072 u77 77) u98 98),Z554⟩,⟨(R u96 Z1653 96),Z5081,(R (R Z7722 u89 89) u116 116),(R u96 Z1653 96)⟩,⟨(R Z2347 u77 77),Z5550,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3167,Z6268,Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4767,(R Z7250 u98 98),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1920,Z5188,Z7828,Z1920⟩,⟨(R u112 Z2483 112),Z5642,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3385,(R Z6540 u98 98),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3441,(R Z6580 u116 116),(R u1 Z39 1)⟩,⟨(R u83 Z1021 83),Z4803,(R Z7280 u116 116),(R u83 Z1021 83)⟩,⟨(R Z1972 u98 98),Z5225,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z5673,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z288,Z3670,Z6757,Z288⟩,⟨Z1322,Z4928,(R (R (R Z7438 u77 77) u89 89) u116 116),Z1322⟩,⟨Z2133,Z5353,Z2133,Z2133⟩,⟨Z2835,Z5782,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R Z6955 u82 82),(R u65 Z441 65)⟩,⟨(R u96 Z1560 96),Z5019,(R Z7551 u82 82),(R u96 Z1560 96)⟩,⟨(R u48 Z2253 48),(R Z5456 u29 29),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3047,(R Z6045 u82 82),Z3047,Z3047⟩⟩,⟨⟨(R Z639 u29 29),(R Z4540 u29 29),(R Z7139 u116 116),(R Z639 u29 29)⟩,⟨Z1770,Z5118,(R Z7750 u98 98),Z1770⟩,⟨(R u112 Z2389 112),(R Z5587 u29 29),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3233,(R Z6330 u77 77),Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z153,Z3510,Z6616,Z153⟩,⟨Z1141,Z4832,(R Z7315 u82 82),Z1141⟩,⟨Z2010,(R Z5259 u29 29),Z2010,Z2010⟩,⟨(R u113 Z2713 113),(R Z5712 u29 29),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z326,Z3715,(R (R Z6829 u89 89) u98 98),Z326⟩,⟨Z1379,Z4945,(R (R Z7462 u77 77) u116 116),Z1379⟩,⟨Z2169,Z5380,Z2169,Z2169⟩,⟨(R Z2892 u116 116),Z5810,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z498,Z4028,(R (R Z6995 u98 98) u116 116),Z498⟩,⟨(R u96 Z1605 96),Z5043,(R (R Z7688 u89 89) u98 98),(R u96 Z1605 96)⟩,⟨Z2295,Z5480,Z2295,Z2295⟩,⟨Z3101,Z6136,Z3101,Z3101⟩⟩,⟨⟨Z717,Z4692,(R (R Z7188 u77 77) u82 82),Z717⟩,⟨Z1822,(R Z5143 u29 29),(R Z7766 u98 98),Z1822⟩,⟨(R u112 Z2431 112),(R Z5606 u29 29),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3264,(R Z6376 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3555,(R Z6657 u116 116),(R (R Z191 u66 66) u67 67)⟩,⟨(R u83 Z1192 83),Z4875,(R Z7357 u98 98),(R u83 Z1192 83)⟩,⟨Z2030,Z5275,Z2030,Z2030⟩,⟨Z2768,(R Z5731 u29 29),Z2768,Z2768⟩⟩,⟨⟨Z353,Z3821,Z6858,Z353⟩,⟨(R u32 Z1432 32),Z4970,(R (R Z7519 u82 82) u89 89),(R u32 Z1432 32)⟩,⟨Z2207,Z5402,Z2207,Z2207⟩,⟨Z2978,Z5839,Z2978,Z2978⟩⟩,⟨⟨Z532,Z4156,Z7020,Z532⟩,⟨(R u32 Z1640 32),Z5067,(R Z7707 u89 89),(R u32 Z1640 32)⟩,⟨Z2326,Z5515,Z2326,Z2326⟩,⟨Z3145,Z6213,Z3145,Z3145⟩⟩,⟨⟨(R Z772 u77 77),Z4749,(R Z7214 u82 82),(R Z772 u77 77)⟩,⟨Z1873,Z5167,(R Z7797 u116 116),Z1873⟩,⟨(R u48 Z2471 48),Z5626,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3326,(R Z6501 u89 89),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3619,Z6704,(R (R Z244 u77 77) u85 85)⟩,⟨(R u96 Z1236 96),(R Z4910 u29 29),(R Z7383 u116 116),(R u96 Z1236 96)⟩,⟨(R u112 Z2071 112),Z5328,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z5747 u29 29),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z400,Z3861,Z6924,Z400⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4997,(R Z7535 u82 82),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2230,(R Z5432 u29 29),Z2230,Z2230⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z5899 u82 82),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4296,(R Z7088 u82 82),(R Z562 u67 67)⟩,⟨(R u96 Z1657 96),Z5089,(R Z7733 u98 98),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),Z5564,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3182,Z6278,Z3182,Z3182⟩⟩,⟨⟨(R u50 Z901 50),(R Z4773 u29 29),(R Z7254 u98 98),(R u50 Z901 50)⟩,⟨Z1925,Z5196,(R Z7835 u116 116),Z1925⟩,⟨(R u113 Z2511 113),Z5647,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3393,(R (R Z6546 u98 98) u116 116),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R Z6556 u98 98),(R u1 Z8 1)⟩,⟨(R u83 Z971 83),Z4786,Z7265,(R u83 Z971 83)⟩,⟨Z1943,Z5202,Z7845,Z1943⟩,⟨(R u113 Z2518 113),(R Z5655 u29 29),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z262,Z3645,Z6722,Z262⟩,⟨(R u96 Z1245 96),Z4915,(R (R (R Z7401 u77 77) u82 82) u98 98),(R u96 Z1245 96)⟩,⟨Z2083,Z5334,Z2083,Z2083⟩,⟨Z2819,(R Z5752 u29 29),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z408 1),Z3868,(R (R Z6936 u77 77) u98 98),(R u1 Z408 1)⟩,⟨(R u32 Z1533 32),(R Z5006 u29 29),(R (R Z7540 u82 82) u116 116),(R u32 Z1533 32)⟩,⟨Z2236,Z5438,Z2236,Z2236⟩,⟨Z3029,(R Z5991 u98 98),Z3029,Z3029⟩⟩,⟨⟨Z588,Z4404,(R Z7093 u82 82),Z588⟩,⟨Z1723,Z5095,(R Z7738 u98 98),Z1723⟩,⟨(R u48 Z2362 48),Z5571,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3193,(R (R Z6310 u77 77) u98 98),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3449,Z6588,(R u1 Z44 1)⟩,⟨(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),Z4812,Z7289,(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53)⟩,⟨Z1989,(R Z5236 u29 29),Z1989,Z1989⟩,⟨(R u113 (R u83 Z2616 83) 113),Z5685,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3683,(R (R Z6779 u77 77) u82 82),(R Z296 u66 66)⟩,⟨Z1352,Z4933,(R (R Z7446 u77 77) u98 98),Z1352⟩,⟨Z2144,(R Z5363 u29 29),Z2144,Z2144⟩,⟨Z2841,Z5792,Z2841,Z2841⟩⟩,⟨⟨Z471,Z3884,(R Z6983 u89 89),Z471⟩,⟨(R u32 Z1578 32),Z5029,(R (R Z7556 u82 82) u116 116),(R u32 Z1578 32)⟩,⟨(R u48 Z2261 48),(R Z5462 u29 29),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3066,Z6084,Z3066,Z3066⟩⟩,⟨⟨Z676,Z4588,(R Z7160 u116 116),Z676⟩,⟨(R (R Z1791 u33 33) u51 51),Z5126,(R (R Z7755 u98 98) u116 116),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2404 48),Z5592,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3249,(R Z6344 u77 77),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z161,Z3521,(R Z6629 u116 116),Z161⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z4851 u29 29),(R (R Z7343 u89 89) u98 98),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2018,(R Z5264 u29 29),Z2018,Z2018⟩,⟨Z2734,(R Z5718 u29 29),Z2734,Z2734⟩⟩,⟨⟨Z335,Z3733,(R Z6834 u89 89),Z335⟩,⟨(R u83 Z1404 83),(R Z4955 u29 29),(R (R Z7474 u77 77) u116 116),(R u83 Z1404 83)⟩,⟨(R Z2186 u98 98),Z5385,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u113 Z2933 113),Z5818,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z509 u66 66),(R Z4080 u29 29),(R Z7000 u98 98),(R Z509 u66 66)⟩,⟨(R u32 Z1628 32),Z5052,(R (R Z7693 u89 89) u98 98),(R u32 Z1628 32)⟩,⟨Z2306,Z5491,Z2306,Z2306⟩,⟨(R (R (R Z3127 u29 29) u53 53) u57 57),Z6156,(R (R (R Z3127 u29 29) u53 53) u57 57),(R (R (R Z3127 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z723,Z4734,(R Z7199 u77 77),Z723⟩,⟨Z1834,Z5149,Z7771,Z1834⟩,⟨(R u112 Z2436 112),Z5611,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6384 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3564,(R Z6672 u116 116),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1206 32),Z4885,Z7367,(R u32 Z1206 32)⟩,⟨(R u48 Z2041 48),Z5298,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2781 u114 114),(R Z5736 u29 29),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z372,Z3829,(R Z6887 u82 82),Z372⟩,⟨(R u96 Z1450 96),Z4981,(R (R Z7524 u82 82) u98 98),(R u96 Z1450 96)⟩,⟨Z2212,Z5411,Z2212,Z2212⟩,⟨Z2991,Z5848,Z2991,Z2991⟩⟩,⟨⟨Z539,Z4204,Z7033,Z539⟩,⟨(R u96 Z1646 96),Z5072,(R Z7713 u89 89),(R u96 Z1646 96)⟩,⟨Z2335,(R Z5537 u29 29),Z2335,Z2335⟩,⟨Z3154,(R Z6237 u82 82),Z3154,Z3154⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4755,(R Z7243 u89 89),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,Z5174,(R Z7806 u116 116),Z1899⟩,⟨(R u112 Z2476 112),Z5632,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3335,(R Z6516 u89 89),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3430,(R Z6561 u98 98),(R u65 Z28 65)⟩,⟨(R u83 (R (R Z986 u67 67) u81 81) 83),Z4792,Z7270,(R u83 (R (R Z986 u67 67) u81 81) 83)⟩,⟨Z1953,Z5212,Z1953,Z1953⟩,⟨(R u50 (R u49 Z2525 49) 50),(R Z5659 u29 29),(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩⟩,⟨⟨Z275,Z3654,(R Z6734 u82 82),Z275⟩,⟨(R (R (R Z1279 u17 17) u29 29) u57 57),Z4921,(R (R (R Z7405 u77 77) u82 82) u116 116),(R (R (R Z1279 u17 17) u29 29) u57 57)⟩,⟨(R (R Z2109 u33 33) u57 57),Z5343,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2823,Z5767,Z2823,Z2823⟩⟩,⟨⟨(R u1 Z417 1),Z3872,(R Z6943 u77 77),(R u1 Z417 1)⟩,⟨(R u96 Z1547 96),(R Z5010 u29 29),(R Z7544 u82 82),(R u96 Z1547 96)⟩,⟨Z2240,(R Z5443 u29 29),Z2240,Z2240⟩,⟨Z3035,Z6012,Z3035,Z3035⟩⟩,⟨⟨Z595,Z4444,(R Z7129 u98 98),Z595⟩,⟨Z1727,(R Z5104 u29 29),(R (R Z7742 u98 98) u116 116),Z1727⟩,⟨(R u112 Z2376 112),Z5578,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3206,(R Z6320 u77 77),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,Z6603,(R u1 Z92 1)⟩,⟨(R u21 Z1100 21),Z4822,(R Z7304 u77 77),(R u21 Z1100 21)⟩,⟨Z1995,Z5242,Z1995,Z1995⟩,⟨(R u50 Z2642 50),Z5696,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z308,Z3701,(R Z6797 u82 82),Z308⟩,⟨(R (R Z1358 u82 82) u89 89),Z4937,(R (R Z7450 u77 77) u98 98),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2157,(R Z5369 u29 29),Z2157,Z2157⟩,⟨Z2866,Z5800,Z2866,Z2866⟩⟩,⟨⟨Z481,Z3980,(R Z6987 u89 89),Z481⟩,⟨(R u32 Z1582 32),Z5035,(R Z7560 u82 82),(R u32 Z1582 32)⟩,⟨(R u112 Z2275 112),Z5467,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,Z6100,Z3078,Z3078⟩⟩,⟨⟨Z680,Z4616,(R Z7177 u89 89),Z680⟩,⟨(R Z1813 u67 67),Z5131,(R Z7759 u98 98),(R Z1813 u67 67)⟩,⟨(R u48 Z2408 48),(R Z5599 u29 29),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3254,(R (R Z6362 u82 82) u98 98),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z184,Z3528,Z6640,Z184⟩,⟨(R u21 Z1162 21),(R Z4858 u29 29),(R Z7348 u89 89),(R u21 Z1162 21)⟩,⟨Z2022,Z5268,Z2022,Z2022⟩,⟨Z2748,(R Z5723 u29 29),Z2748,Z2748⟩⟩,⟨⟨Z342,Z3759,(R Z6839 u98 98),Z342⟩,⟨(R u32 Z1414 32),Z4960,(R (R (R Z7512 u82 82) u89 89) u98 98),(R u32 Z1414 32)⟩,⟨Z2193,Z5392,Z2193,Z2193⟩,⟨Z2958,Z5822,Z2958,Z2958⟩⟩,⟨⟨Z517,Z4096,Z7008,Z517⟩,⟨(R u32 Z1632 32),Z5059,(R Z7697 u89 89),(R u32 Z1632 32)⟩,⟨Z2311,Z5497,Z2311,Z2311⟩,⟨Z3133,(R Z6193 u98 98),Z3133,Z3133⟩⟩,⟨⟨Z737,Z4738,(R Z7207 u82 82),Z737⟩,⟨Z1851,Z5155,Z7779,Z1851⟩,⟨(R u48 Z2460 48),Z5616,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3317,(R Z6393 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3579,Z6686,(R u1 Z207 1)⟩,⟨(R u32 Z1216 32),Z4903,Z7372,(R u32 Z1216 32)⟩,⟨(R u48 Z2050 48),Z5315,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2786 u114 114),(R Z5740 u29 29),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z379,Z3852,(R Z6903 u82 82),Z379⟩,⟨(R u96 Z1457 96),Z4986,(R (R Z7528 u82 82) u98 98),(R u96 Z1457 96)⟩,⟨Z2219,Z5421,Z2219,Z2219⟩,⟨(R Z2997 u114 114),Z5858,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z545,Z4228,(R Z7058 u98 98),Z545⟩,⟨(R u96 Z1650 96),Z5078,(R (R Z7718 u89 89) u116 116),(R u96 Z1650 96)⟩,⟨(R Z2344 u77 77),Z5543,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3163,Z6257,Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4761,(R Z7247 u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1912,Z5181,Z7817,Z1912⟩,⟨(R u112 Z2480 112),Z5637,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3351,(R Z6533 u98 98),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3436,Z6569,(R u1 Z36 1)⟩,⟨(R Z1010 u19 19),Z4799,Z7275,(R Z1010 u19 19)⟩,⟨Z1960,Z5220,Z1960,Z1960⟩,⟨(R u50 (R u49 Z2529 49) 50),Z5667,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z282,Z3665,(R Z6754 u98 98),Z282⟩,⟨Z1316,Z4925,(R (R Z7409 u77 77) u82 82),Z1316⟩,⟨Z2128,Z5347,Z2128,Z2128⟩,⟨Z2831,Z5773,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z424 1),Z3876,(R Z6951 u82 82),(R u1 Z424 1)⟩,⟨(R u96 Z1557 96),Z5015,(R Z7548 u82 82),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),Z5449,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3043,Z6037,Z3043,Z3043⟩⟩,⟨⟨Z616,(R Z4520 u29 29),(R Z7134 u98 98),Z616⟩,⟨(R u50 Z1732 50),Z5115,(R Z7747 u98 98),(R u50 Z1732 50)⟩,⟨(R u112 Z2386 112),Z5584,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3211,(R (R Z6326 u77 77) u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3467,Z6609,Z141⟩,⟨Z1114,Z4829,(R Z7312 u82 82),Z1114⟩,⟨Z2002,Z5251,Z2002,Z2002⟩,⟨Z2648,Z5707,Z2648,Z2648⟩⟩,⟨⟨Z320,Z3708,(R Z6802 u82 82),Z320⟩,⟨Z1372,Z4942,(R Z7454 u77 77),Z1372⟩,⟨Z2165,Z5375,Z2165,Z2165⟩,⟨(R Z2887 u116 116),Z5806,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z492,Z4000,(R Z6992 u98 98),Z492⟩,⟨(R u96 Z1602 96),Z5040,(R Z7564 u82 82),(R u96 Z1602 96)⟩,⟨(R u112 Z2285 112),Z5474,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3094,(R Z6130 u98 98),Z3094,Z3094⟩⟩,⟨⟨Z714,Z4668,Z7181,Z714⟩,⟨Z1818,(R Z5140 u29 29),(R Z7763 u98 98),Z1818⟩,⟨(R u112 Z2428 112),(R Z5603 u29 29),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3260,(R Z6368 u82 82),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3540,Z6652,(R (R Z188 u66 66) u67 67)⟩,⟨(R u83 Z1180 83),Z4864,(R Z7354 u98 98),(R u83 Z1180 83)⟩,⟨Z2027,Z5272,Z2027,Z2027⟩,⟨(R u50 Z2753 50),(R Z5728 u29 29),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨(R Z349 u67 67),Z3763,(R Z6846 u98 98),(R Z349 u67 67)⟩,⟨(R u32 Z1425 32),Z4966,(R (R (R Z7516 u82 82) u89 89) u116 116),(R u32 Z1425 32)⟩,⟨Z2203,Z5397,Z2203,Z2203⟩,⟨Z2965,Z5833,Z2965,Z2965⟩⟩,⟨⟨Z529,Z4124,Z7015,Z529⟩,⟨(R u32 Z1637 32),Z5064,(R Z7704 u89 89),(R u32 Z1637 32)⟩,⟨Z2315,Z5505,Z2315,Z2315⟩,⟨Z3141,Z6203,Z3141,Z3141⟩⟩,⟨⟨Z746,Z4743,(R Z7211 u82 82),Z746⟩,⟨(R Z1869 u116 116),Z5160,(R Z7784 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2465 48),Z5623,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3323,(R Z6400 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3616,Z6698,(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),Z4907,Z7376,(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z5320,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2797,(R Z5744 u29 29),Z2797,Z2797⟩⟩,⟨⟨Z386,Z3858,Z6916,Z386⟩,⟨(R (R Z1515 u77 77) u89 89),Z4992,(R Z7532 u82 82),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2227,Z5429,Z2227,Z2227⟩,⟨Z3009,Z5869,Z3009,Z3009⟩⟩,⟨⟨Z557,(R Z4272 u29 29),(R (R Z7084 u82 82) u89 89),Z557⟩,⟨(R u96 Z1654 96),Z5082,(R Z7724 u89 89),(R u96 Z1654 96)⟩,⟨Z2348,Z5552,Z2348,Z2348⟩,⟨Z3179,(R Z6270 u116 116),Z3179,Z3179⟩⟩,⟨⟨Z894,Z4768,(R (R Z7251 u98 98) u116 116),Z894⟩,⟨Z1922,Z5192,Z7829,Z1922⟩,⟨(R u112 Z2484 112),Z5644,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3386,(R Z6541 u98 98),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3443,Z6581,(R u1 Z40 1)⟩,⟨(R u83 Z1023 83),Z4804,(R Z7281 u116 116),(R u83 Z1023 83)⟩,⟨Z1974,Z5228,Z1974,Z1974⟩,⟨(R u113 Z2612 113),Z5674,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z289,Z3672,(R Z6758 u116 116),Z289⟩,⟨Z1327,Z4929,(R (R Z7439 u77 77) u89 89),Z1327⟩,⟨Z2134,Z5354,Z2134,Z2134⟩,⟨Z2836,Z5784,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R Z6956 u82 82),(R u65 Z447 65)⟩,⟨(R u96 Z1561 96),Z5020,(R (R Z7552 u82 82) u116 116),(R u96 Z1561 96)⟩,⟨(R u48 Z2254 48),(R Z5457 u29 29),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3049,(R Z6061 u98 98),Z3049,Z3049⟩⟩,⟨⟨Z640,(R Z4548 u29 29),(R Z7146 u116 116),Z640⟩,⟨Z1774,Z5120,(R Z7751 u98 98),Z1774⟩,⟨(R u112 Z2390 112),Z5588,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3234,(R Z6332 u77 77),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z154,Z3512,Z6617,Z154⟩,⟨(R (R Z1142 u82 82) u85 85),Z4833,(R Z7316 u82 82),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2014,(R Z5260 u29 29),Z2014,Z2014⟩,⟨(R u113 Z2718 113),(R Z5713 u29 29),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z328,Z3716,(R Z6830 u89 89),Z328⟩,⟨(R Z1385 u19 19),Z4946,(R Z7463 u77 77),(R Z1385 u19 19)⟩,⟨Z2172,Z5381,Z2172,Z2172⟩,⟨(R u113 Z2921 113),Z5813,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z501,Z4032,(R Z6996 u98 98),Z501⟩,⟨(R u96 Z1606 96),Z5045,(R (R Z7689 u89 89) u98 98),(R u96 Z1606 96)⟩,⟨Z2301,Z5484,Z2301,Z2301⟩,⟨(R Z3103 u116 116),Z6140,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z718 u77 77),Z4708,(R (R Z7191 u77 77) u89 89),(R Z718 u77 77)⟩,⟨Z1824,(R Z5144 u29 29),(R Z7767 u98 98),Z1824⟩,⟨(R u112 Z2432 112),(R Z5607 u29 29),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6377 u82 82) u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3557,(R Z6658 u116 116),(R Z193 u66 66)⟩,⟨(R u83 Z1193 83),Z4878,(R Z7358 u98 98),(R u83 Z1193 83)⟩,⟨(R u48 Z2032 48),Z5288,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2774,(R Z5732 u29 29),Z2774,Z2774⟩⟩,⟨⟨Z354,Z3823,(R Z6863 u116 116),Z354⟩,⟨(R u96 Z1440 96),Z4973,(R (R Z7520 u82 82) u89 89),(R u96 Z1440 96)⟩,⟨Z2208,Z5403,Z2208,Z2208⟩,⟨Z2982,Z5841,Z2982,Z2982⟩⟩,⟨⟨Z533,Z4164,(R Z7026 u116 116),Z533⟩,⟨(R u32 Z1642 32),Z5068,(R Z7708 u89 89),(R u32 Z1642 32)⟩,⟨Z2327,Z5516,Z2327,Z2327⟩,⟨Z3146,Z6214,Z3146,Z3146⟩⟩,⟨⟨(R Z773 u77 77),Z4750,(R (R Z7238 u89 89) u98 98),(R Z773 u77 77)⟩,⟨(R Z1893 u33 33),Z5168,Z7800,(R Z1893 u33 33)⟩,⟨(R u112 Z2472 112),Z5627,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3327,(R Z6504 u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z247,Z3620,Z6713,Z247⟩,⟨(R u96 Z1238 96),Z4911,(R Z7384 u116 116),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),Z5330,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z5748 u29 29),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z3862,Z6929,Z403⟩,⟨Z1519,Z5000,(R Z7536 u82 82),Z1519⟩,⟨Z2231,Z5433,Z2231,Z2231⟩,⟨(R (R Z3023 u51 51) u57 57),Z5934,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),(R Z4328 u29 29),(R (R Z7089 u82 82) u116 116),(R Z563 u67 67)⟩,⟨(R u96 Z1658 96),Z5090,(R Z7734 u98 98),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),Z5566,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3184,Z6290,Z3184,Z3184⟩⟩,⟨⟨(R u50 Z902 50),Z4774,(R Z7255 u98 98),(R u50 Z902 50)⟩,⟨Z1930,(R Z5197 u29 29),(R Z7836 u116 116),Z1930⟩,⟨(R u113 Z2512 113),Z5650,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3394,(R (R Z6547 u98 98) u116 116),Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33250 ok33250)
