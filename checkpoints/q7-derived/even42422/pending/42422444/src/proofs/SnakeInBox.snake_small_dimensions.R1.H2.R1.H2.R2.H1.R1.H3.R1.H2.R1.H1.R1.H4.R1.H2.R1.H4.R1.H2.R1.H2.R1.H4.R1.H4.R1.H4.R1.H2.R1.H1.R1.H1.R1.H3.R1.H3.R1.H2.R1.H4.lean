import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s25058 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 8043591149838238384156) (lf 122889) (lf 122889)) (node (lf 1531963) (lf 107762944606220) (lf 1531963) (lf 1531963)) (node (lf 1126021967399051474) (lf 945863679390810124) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 69826975227999)) (node (node (lf 10330573028833030774804) (lf 9150512888952648220702) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 2105535) (lf 1157540563961659428) (lf 2105535) (lf 2105535)) (node (lf 1925349) (lf 945864778902454286) (lf 1925349) (lf 1925349)) (lf 3260709)) (node (node (lf 57728185999369) (lf 7822338320538517733428) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241755211) (lf 1157562559563251828) (lf 6241755211) (lf 6241755211)) (node (lf 132507192090831) (lf 1098976173398310938) (lf 132507192090831) (lf 132507192090831)) (lf 3260771)) (node (node (lf 133053122248883) (lf 9298140910026889052236) (lf 133053122248883) (lf 133053122248883)) (node (lf 117112149942421) (lf 97861501337608) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 8781596032871411892274) (lf 69826975031351) (lf 69826975031351)) (lf 8043492064049366286352))) (node (node (node (lf 42334217707533) (lf 8043699236229295472668) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124085) (lf 141298384551950) (lf 4094124085) (lf 4094124085)) (node (lf 14832853149) (lf 1071938082556772366) (lf 14832853149) (lf 14832853149)) (lf 1056881)) (node (node (lf 85837127663781805736280076) (lf 8043618178033072422952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521434181) (lf 1157533967831318578) (lf 178126521434181) (lf 178126521434181)) (node (lf 1621361844068098120) (lf 1126015363751493646) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3424565)) (node (node (lf 1433773) (lf 9371864823832450269238) (lf 1433773) (lf 1433773)) (node (lf 61028197556239) (lf 108856348885000) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584210993) (lf 137447141359642) (lf 7584210993) (lf 7584210993)) (lf 3482023)) (node (node (lf 134702322573461) (lf 9372062995410194464846) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564384979) (lf 1071965570347876360) (lf 14564384979) (lf 14564384979)) (node (lf 66528440393817) (lf 1098987168514785350) (lf 66528440393817) (lf 66528440393817)) (lf 9372026932528314974224))) (node (node (node (lf 82209907429036952849072140) (lf 6641611579735509680158) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091037) (lf 141304022384654) (lf 16980091037) (lf 16980091037)) (node (lf 14967070935) (lf 882795691481792526) (lf 14967070935) (lf 14967070935)) (lf 3178765)) (node (node (lf 270353) (lf 9371729710346070769708) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 141300532330566) (lf 118211393167559) (lf 118211393167559)) (node (lf 1117024664621220008) (lf 7305712375291212873748) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3342661)) (node (node (lf 61026049777679) (lf 8043699252721969889338) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 90162369609736) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 747687703063347236) (lf 16309182643) (lf 16309182643)) (lf 3506553)) (node (node (lf 65425170161703) (lf 9372081028500401651824) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901719) (lf 1126030756914511880) (lf 8120901719) (lf 8120901719)) (lf 68727731871803) (lf 8043618169236979400728))) (node (node (node (lf 117110136316053) (lf 8043600158137004769310) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325179) (lf 141300532297754) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 882803388063301646) (lf 1827037) (lf 1827037)) (lf 3490073)) (node (node (lf 125356406538405) (lf 9371765740242601426990) (lf 125356406538405) (lf 125356406538405)) (node (lf 128107132035269) (lf 137449758998602) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389238829) (lf 1107975676205760538) (lf 8389238829) (lf 8389238829)) (lf 3277139)) (node (node (lf 7583703057) (lf 9150503904843137646664) (lf 7583703057) (lf 7583703057)) (node (lf 119861130461395) (lf 90164919828488) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641205973) (lf 1125991174495617062) (lf 136905641205973) (lf 136905641205973)) (lf 3441023)) (node (node (lf 8120639543) (lf 141300398063624) (lf 8120639543) (lf 8120639543)) (node (lf 16711884953) (lf 107756703137804) (lf 16711884953) (lf 16711884953)) (lf 2072701) (lf 7822131141761518780444)))) (node (node (node (node (lf 581647) (lf 7379535384781250838556) (lf 581647) (lf 581647)) (node (lf 67623924949019) (lf 141301337702412) (lf 67623924949019) (lf 67623924949019)) (node (lf 137453719216338) (lf 1098987168514752524) (lf 137453719216338) (lf 137453719216338)) (lf 115457138711704186097745982)) (node (node (lf 14563877013) (lf 8855419026968287068190) (lf 14563877013) (lf 14563877013)) (node (lf 2105533) (lf 1157562554194542628) (lf 2105533) (lf 2105533)) (node (lf 16443580645) (lf 1107994367903711246) (lf 16443580645) (lf 16443580645)) (lf 3424553)) (node (node (lf 128104447402149) (lf 9150548929844295155764) (lf 128104447402149) (lf 128104447402149)) (node (lf 120960239378628) (lf 1744928776) (lf 120960239378628) (lf 120960239378628)) (node (lf 132507191861423) (lf 1044942872669356058) (lf 132507191861423) (lf 132507191861423)) (lf 3211625)) (node (node (lf 29140480991253) (lf 9372026965513663807564) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 1098976173398310920) (lf 134704470204565) (lf 134704470204565)) (node (lf 1684415537855774774) (lf 9224443991430813040690) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9150359758868735950864))) (node (node (node (lf 2080514063) (lf 8043735265026314502172) (lf 2080514063) (lf 2080514063)) (node (lf 4094074909) (lf 141300398063630) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 97859890528270) (lf 16980353229) (lf 16980353229)) (lf 2105585)) (node (node (lf 120958896832669) (lf 9298077839840896450600) (lf 120958896832669) (lf 120958896832669)) (node (lf 125908377215173) (lf 1157555958064201778) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789388457) (lf 1108016358136594446) (lf 132506789388457) (lf 132506789388457)) (lf 3350935)) (node (node (lf 1925293) (lf 9150539923744552026166) (lf 1925293) (lf 1925293)) (node (lf 131406606491847) (lf 130849265795080) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731804336) (lf 1108000964973576218) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3277173)) (node (node (lf 134702859460773) (lf 9298140915524447191126) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804653068499) (lf 127550328750088) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445145505848) (lf 9224444002425929318470) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 6641530511643681980440))) (node (node (node (lf 13959954577) (lf 8855220868584682405918) (lf 13959954577) (lf 13959954577)) (node (lf 4228341807) (lf 1157552657516003348) (lf 4228341807) (lf 4228341807)) (node (lf 14967038159) (lf 1071946878649925646) (lf 14967038159) (lf 14967038159)) (lf 3440913)) (node (node (lf 1319057) (lf 7600977387255553949740) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 1157559257941311558) (lf 1646665) (lf 1646665)) (node (lf 876619) (lf 9002902902068126203924) (lf 876619) (lf 876619)) (lf 3539273)) (node (node (lf 16040468655) (lf 8043708259921224646714) (lf 16040468655) (lf 16040468655)) (node (lf 16174948559) (lf 108856348983304) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 7748524313849688014884) (lf 66528305913909) (lf 66528305913909)) (lf 3244411)) (node (node (lf 135802102669479) (lf 10805583898) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 91262015356940) (lf 8120901705) (lf 8120901705)) (lf 13946306040904549089338) (lf 9371864807339775852568))) (node (node (node (lf 116560313417877) (lf 7600896314765679738910) (lf 116560313417877) (lf 116560313417877)) (node (lf 12819226783) (lf 141301337702426) (lf 12819226783) (lf 12819226783)) (node (lf 1826977) (lf 1044932977064558606) (lf 1826977) (lf 1826977)) (lf 3326235)) (node (node (lf 1324087980348211239) (lf 7600977388355065577518) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1044949476249747652) (lf 1157559258746617938) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1639378441197944876) (lf 891803990382395418) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3359063)) (node (node (lf 16174686381) (lf 9298239987019668127816) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1125990074983677960) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 891810587720859698) (lf 139104664461493) (lf 139104664461493)) (lf 7526956208386795044880)) (node (node (lf 8120639529) (lf 115459526115336) (lf 8120639529) (lf 8120639529)) (node (lf 67626206978123) (lf 127550328356876) (lf 67626206978123) (lf 67626206978123)) (lf 8389615677) (lf 9150296715071022415900)))) (node (node (node (node (lf 2751668233) (lf 7896044218846057807900) (lf 2751668233) (lf 2751668233)) (node (lf 12685107379) (lf 141303619682316) (lf 12685107379) (lf 12685107379)) (node (lf 8389369947) (lf 1108000964973576204) (lf 8389369947) (lf 8389369947)) (lf 9445881521099734106302)) (node (node (lf 50031738724379) (lf 9150666011339979096094) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 1157540564095877158) (lf 1450145) (lf 1450145)) (node (lf 16443547813) (lf 130849266286606) (lf 16443547813) (lf 16443547813)) (lf 3359023)) (node (node (lf 128105521160357) (lf 9371927873127721943092) (lf 128105521160357) (lf 128105521160357)) (node (lf 14765629636) (lf 4966154248) (lf 14765629636) (lf 14765629636)) (node (lf 1144046262788374734) (lf 1126007667169984538) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3309933)) (node (node (lf 64324987297813) (lf 8855392031758801862734) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 107757106135048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310192311) (lf 9076689904751377694788) (lf 140204310192311) (lf 140204310192311)) (lf 7527109330774125920272))) (node (node (node (lf 43433863553039) (lf 9298140883638609985564) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685107381) (lf 115459526115342) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 115454224056334) (lf 8523604059) (lf 8523604059)) (lf 3285391)) (node (node (lf 52231030431771) (lf 9150566937645734903848) (lf 52231030431771) (lf 52231030431771)) (node (lf 125358554284229) (lf 107762944655428) (lf 125358554284229) (lf 125358554284229)) (node (lf 136905372803273) (lf 747678904554307604) (lf 136905372803273) (lf 136905372803273)) (lf 3473729)) (node (node (lf 128655344124076) (lf 9371927874227233570870) (lf 128655344124076) (lf 128655344124076)) (node (lf 130856783577295) (lf 81365605449736) (lf 130856783577295) (lf 130856783577295)) (node (lf 16846332147) (lf 1108013059601661978) (lf 16846332147) (lf 16846332147)) (lf 3252619)) (node (node (lf 9002839869819446395028) (lf 9150666044325327929434) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650899) (lf 137447141359624) (lf 16577650899) (lf 16577650899)) (lf 136905641238713) (lf 6862900447727854010392))) (node (node (node (lf 29139004497941) (lf 7527082316872943042590) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309023) (lf 1157560354097512468) (lf 4228309023) (lf 4228309023)) (node (lf 14966972575) (lf 882796790993436686) (lf 14966972575) (lf 14966972575)) (lf 3178773)) (node (node (lf 160532187643941) (lf 9371864818334892130348) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259970569) (lf 115459526115402) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 747687700647411738) (lf 16846282987) (lf 16846282987)) (lf 3293515)) (node (node (lf 16040583343) (lf 9371909862027747311674) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 130849265893384) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 1125990074983989284) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3416479)) (node (node (lf 12282388647) (lf 17247076360) (lf 12282388647) (lf 12282388647)) (node (lf 14564384969) (lf 4966170636) (lf 14564384969) (lf 14564384969)) (lf 140204578791611) (lf 6346391615862070296604))) (node (node (node (lf 14429905049) (lf 8855274911780210950174) (lf 14429905049) (lf 14429905049)) (node (lf 516145) (lf 134151224066074) (lf 516145) (lf 516145)) (node (lf 1810593) (lf 891820483057057806) (lf 1810593) (lf 1810593)) (lf 3473693)) (node (node (lf 12215189671) (lf 9371864819434403758126) (lf 12215189671) (lf 12215189671)) (node (lf 50033081294923) (lf 1157560359734657128) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574767) (lf 1098969576328445978) (lf 69826572574767) (lf 69826572574767)) (lf 3440993)) (node (node (lf 168228903354419) (lf 8855365009061525962828) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135158293) (lf 91264431472648) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618382004) (lf 9076689894855773044786) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 7526974222785304559632)) (node (node (lf 12416639129) (lf 141303619682312) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 91264431472652) (lf 52232909840411) (lf 52232909840411)) (lf 139105067245757) (lf 8043537106642709839900)))) (node (node (node (node (lf 40134926016521) (lf 9297996768450533867548) (lf 40134926016521) (lf 40134926016521)) (node (lf 138001528610995) (lf 10804740110) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369885) (lf 891794094777597966) (lf 8389369885) (lf 8389369885)) (lf 2105473)) (node (node (lf 1286173) (lf 9372080983420424912926) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1157560355305472038) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 1044950569250865166) (lf 66528037642313) (lf 66528037642313)) (lf 3277107)) (node (node (lf 1044936279962468516) (lf 7527109351664846848054) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 52232104534087) (lf 90162369511432) (lf 52232104534087) (lf 52232104534087)) (node (lf 1144045712696787118) (lf 1098987168514752538) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3244399)) (node (node (lf 103915996995733) (lf 8855419053356566134862) (lf 103915996995733) (lf 103915996995733)) (node (lf 65426781003847) (lf 1126007667169984520) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371592886) (lf 1126007667170033732) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 8043699229632225706000))) (node (node (node (lf 44531361898509) (lf 6862945487022662680606) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058221) (lf 141303619682318) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 135247849275406) (lf 6376054815) (lf 6376054815)) (lf 3449251)) (node (node (lf 1318945) (lf 9298275998224501112872) (lf 1318945) (lf 1318945)) (node (lf 5302198343) (lf 1157555959272161348) (lf 5302198343) (lf 5302198343)) (node (lf 1117024664621449416) (lf 1071938082556821524) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3178821)) (node (node (lf 11879686309) (lf 9298276005921082507318) (lf 11879686309) (lf 11879686309)) (node (lf 5436465225) (lf 81368826675208) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 1126030756914511898) (lf 16577880275) (lf 16577880275)) (lf 3408249)) (node (node (lf 31339772796967) (lf 9372063002007264231514) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 1126015363751493640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445854496202495295672) (lf 9150296712871999160344))) (node (node (node (lf 1243022086335823893) (lf 8855247890182446678046) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341855) (lf 141298384551962) (lf 8523341855) (lf 8523341855)) (node (lf 761945) (lf 1044926379994693646) (lf 761945) (lf 761945)) (lf 3375385)) (node (node (lf 125906229502117) (lf 9150566939844758159404) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 141303216980042) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584178221) (lf 945846087204503578) (lf 7584178221) (lf 7584178221)) (lf 3457359)) (node (node (lf 3288703017) (lf 9371927876426256826426) (lf 3288703017) (lf 3288703017)) (node (lf 185823505580115) (lf 747687700647411720) (lf 185823505580115) (lf 185823505580115)) (node (lf 134706483601589) (lf 882796791396335654) (lf 134706483601589) (lf 134706483601589)) (lf 3539325)) (node (node (lf 135802505322663) (lf 141297176444936) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 801722100888010764) (lf 16711885013) (lf 16711885013)) (lf 9372081034555501002938) (lf 6862900449926877265948))) (node (node (node (lf 14362787992) (lf 8043681222930297585694) (lf 14362787992) (lf 14362787992)) (node (lf 1564861) (lf 137449758998554) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 1098986069003108366) (lf 2105553) (lf 2105553)) (lf 3490079)) (node (node (lf 57727112241189) (lf 9372080992216517935150) (lf 57727112241189) (lf 57727112241189)) (node (lf 1486246157188972619) (lf 1157560360137310318) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13503584177088541573166) (lf 891810587452260378) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3539297)) (node (node (lf 133602945179827) (lf 9371900864724097204300) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311307530389) (lf 1107976775717404680) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023543) (lf 1098976173398507570) (lf 2023543) (lf 2023543)) (lf 6420178585559972954128)) (node (node (lf 16711622837) (lf 10804740108) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 945853783786012684) (lf 67626072694811) (lf 67626072694811)) (lf 1153060609204125884) (lf 6862972507520915324956))))) (node (node (node (node (node (lf 319497) (lf 6863008536317934354460) (lf 319497) (lf 319497)) (node (lf 67624059232283) (lf 141300398063628) (lf 67624059232283) (lf 67624059232283)) (node (lf 122060556427474) (lf 1126007667169984524) (lf 122060556427474) (lf 122060556427474)) (lf 69826975227967)) (node (node (lf 10330573028833030774792) (lf 9298086841542593069086) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548473) (lf 1157552658589745188) (lf 1548473) (lf 1548473)) (node (lf 1990885) (lf 1044943972181000206) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 89464347826477860678565896) (lf 9150503893848021368884) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5167996941) (lf 1126035157578367094) (lf 5167996941) (lf 5167996941)) (node (lf 132507192090799) (lf 1125997771565187098) (lf 132507192090799) (lf 132507192090799)) (lf 3309923)) (node (node (lf 133053390684339) (lf 9371927886321861476428) (lf 133053390684339) (lf 133053390684339)) (node (lf 134704470319253) (lf 945853783786012680) (lf 134704470319253) (lf 134704470319253)) (node (lf 1684415537923154006) (lf 9002956961756329164850) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 8855148803294062952464))) (node (node (node (lf 42334217805837) (lf 9298077833243826683932) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124077) (lf 97867339808782) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 1125981278890524686) (lf 14832804045) (lf 14832804045)) (lf 2105599)) (node (node (lf 85837127663781805736230924) (lf 9371846801737359360040) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178126521466949) (lf 141299190153266) (lf 178126521466949) (lf 178126521466949)) (node (lf 1621361844068098088) (lf 1071984262045827086) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359031)) (node (node (lf 15772016813) (lf 7896134305132256542774) (lf 15772016813) (lf 15772016813)) (node (lf 61028197523471) (lf 4966170632) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584161873) (lf 1044950569250865178) (lf 7584161873) (lf 7584161873)) (lf 3506545)) (node (node (lf 101716973625493) (lf 9298239993616737894484) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 1098987168514752520) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 1126008766681661510) (lf 66528440393785) (lf 66528440393785)) (lf 9372080975723843518480))) (node (node (node (lf 82209907429036952849072136) (lf 6862972508620426952734) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9298010295745849426076) (lf 88520618360852) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14967070927) (lf 891802890870751246) (lf 14967070927) (lf 14967070927)) (lf 3244301)) (node (node (lf 1319071) (lf 9371765739143089799212) (lf 1319071) (lf 1319071)) (node (lf 13826064583) (lf 1157540566243360838) (lf 13826064583) (lf 13826064583)) (node (lf 1925227) (lf 7305793440084505690132) (lf 1925227) (lf 1925227)) (lf 3293511)) (node (node (lf 11142328850567662002190) (lf 9150503897146556252218) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965201) (lf 91262015455240) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 7305712384087305895972) (lf 2007157) (lf 2007157)) (lf 3539321)) (node (node (lf 11437512784544570728498) (lf 9372081032898448162936) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 5973401625) (lf 1126034055449444360) (lf 5973401625) (lf 5973401625)) (lf 69827243499579) (lf 8043699234030272217112))) (node (node (node (lf 98966516727957) (lf 9297978755151535980574) (lf 98966516727957) (lf 98966516727957)) (node (lf 12819292335) (lf 10805133338) (lf 12819292335) (lf 12819292335)) (node (lf 1827033) (lf 891810587452260366) (lf 1827033) (lf 1827033)) (lf 3522841)) (node (node (lf 125356406571173) (lf 8043618181331607306286) (lf 125356406571173) (lf 125356406571173)) (node (lf 128107668906181) (lf 141304022384714) (lf 128107668906181) (lf 128107668906181)) (node (lf 1639378441600843852) (lf 1125990074983677978) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3293523)) (node (node (lf 11879702697) (lf 9371864833728054919240) (lf 11879702697) (lf 11879702697)) (node (lf 133055269994707) (lf 945846087204503560) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905641205941) (lf 7305793456577180106802) (lf 136905641205941) (lf 136905641205941)) (lf 3473791)) (node (node (lf 3825639449) (lf 108862456250376) (lf 3825639449) (lf 3825639449)) (node (lf 9150562459341049888920) (lf 108856348983308) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 8389615733) (lf 7895918118056491204636)))) (node (node (node (node (lf 581671) (lf 7527109337371195686940) (lf 581671) (lf 581671)) (node (lf 11585104751533025091634) (lf 141302814277644) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 137453853434066) (lf 1107994367903711244) (lf 137453853434066) (lf 137453853434066)) (lf 115457138711701987074490430)) (node (node (lf 972878685320454292) (lf 9150566932148176764958) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1515697) (lf 1157532867514368038) (lf 1515697) (lf 1515697)) (node (lf 15638241477) (lf 1126008766681628686) (lf 15638241477) (lf 15638241477)) (lf 3457321)) (node (node (lf 128104984289447) (lf 8855419039062914973748) (lf 128104984289447) (lf 128104984289447)) (node (lf 120960239378628) (lf 91262015340552) (lf 120960239378628) (lf 120960239378628)) (node (lf 140203773485263) (lf 1071964470836232218) (lf 140203773485263) (lf 140203773485263)) (lf 3309929)) (node (node (lf 64324987412517) (lf 9298276018015710412876) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 1107983372787269640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204444672215) (lf 7748524331441874059332) (lf 140204444672215) (lf 140204444672215)) (lf 7527082309176361648144))) (node (node (node (lf 5301739535) (lf 8043744272225569259548) (lf 5301739535) (lf 5301739535)) (node (lf 8389107765) (lf 108862456250382) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 107756703137806) (lf 16980353181) (lf 16980353181)) (lf 3187075)) (node (node (lf 990895282853224596) (lf 9371864816135868874792) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1026937276964864197) (lf 1157559256599134258) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136904835899593) (lf 1126030756914511886) (lf 136904835899593) (lf 136904835899593)) (lf 3375425)) (node (node (lf 1532079) (lf 9371900852629469298742) (lf 1532079) (lf 1532079)) (node (lf 1071978771065200838) (lf 134148203331592) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1153054011731607728) (lf 1126015363751493658) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3309941)) (node (node (lf 134702322458773) (lf 9371927891819419615318) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038163) (lf 130849266286600) (lf 14967038163) (lf 14967038163)) (node (lf 113643749955257345633878072) (lf 9224471024023693590598) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 6862891440528599253016))) (node (node (node (lf 114361021759633) (lf 9150368773764572102686) (lf 114361021759633) (lf 114361021759633)) (node (lf 4228341791) (lf 1071945231933227028) (lf 4228341791) (lf 4228341791)) (node (lf 17114587351) (lf 1107975676205760526) (lf 17114587351) (lf 17114587351)) (lf 3457297)) (node (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1157560357452955718) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255299691) (lf 9224263830953043476500) (lf 8255299691) (lf 8255299691)) (lf 3162443)) (node (node (lf 131403519221927) (lf 8043735281518988918842) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432137) (lf 4966268936) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 9002902910864219226148) (lf 68727329169461) (lf 68727329169461)) (lf 3277179)) (node (node (lf 16577405111) (lf 141302814277665) (lf 16577405111) (lf 16577405111)) (node (lf 5973286937) (lf 97859890429964) (lf 5973286937) (lf 5973286937)) (lf 140204713140467) (lf 9150539907251877609496))) (node (node (node (lf 954862087519273109) (lf 7822257243650597011486) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 17114325167) (lf 127554154201114) (lf 17114325167) (lf 17114325167)) (node (lf 1810649) (lf 1071954575231434766) (lf 1810649) (lf 1810649)) (lf 3375389)) (node (node (lf 100617059377319) (lf 8043699246124900122670) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044953874296258756) (lf 1157560358258262098) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 945847186716147738) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 16174686377) (lf 9372026963314640552008) (lf 16174686377) (lf 16174686377)) (node (lf 64327403610195) (lf 801731996492808200) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664330421) (lf 8560181060790966075442) (lf 139104664330421) (lf 139104664330421)) (lf 5829873768000938803216)) (node (node (lf 8120639513) (lf 141301337702408) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978075) (lf 134148203429900) (lf 67626206978075) (lf 67626206978075)) (lf 8389566557) (lf 9297870667660967264284)))) (node (node (node (node (lf 4899282953) (lf 8043618171436002656284) (lf 4899282953) (lf 4899282953)) (node (lf 138001394393267) (lf 141303753916428) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869853) (lf 1126015363751493644) (lf 6241869853) (lf 6241869853)) (lf 9445881521099733975230)) (node (node (lf 50031738740763) (lf 9298239963929923944478) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 1157552658723962918) (lf 2105521) (lf 2105521)) (node (lf 15369543845) (lf 134148203823118) (lf 15369543845) (lf 15369543845)) (lf 3162419)) (node (node (lf 828759099802173604) (lf 9372026952319524274228) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 120960239378628) (lf 115454223941640) (lf 120960239378628) (lf 120960239378628)) (node (lf 1144046262788374702) (lf 945864778902454298) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3342701)) (node (node (lf 93091568025198314593222676) (lf 8855401038958056620110) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 945863679390810120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050661371822294) (lf 9224263857341322543172) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 8043618164838932889616))) (node (node (node (lf 5301854223) (lf 9371927859933582409756) (lf 5301854223) (lf 5301854223)) (node (lf 12685107373) (lf 141302814277646) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 127550328356878) (lf 6376087583) (lf 6376087583)) (lf 3318163)) (node (node (lf 86441664369572614550798350) (lf 9150666016837537234984) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125358554316997) (lf 141300398112836) (lf 125358554316997) (lf 125358554316997)) (node (lf 136905372803241) (lf 882786895388688404) (lf 136905372803241) (lf 136905372803241)) (lf 3506497)) (node (node (lf 1417261) (lf 9150666024534118629430) (lf 1417261) (lf 1417261)) (node (lf 1071978771065200838) (lf 747678904554258440) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16443662547) (lf 1126027458379579418) (lf 16443662547) (lf 16443662547)) (lf 3277175)) (node (node (lf 9002857884217955877012) (lf 9298239996915272777818) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 1071972167417741320) (lf 135804653068487) (lf 135804653068487)) (lf 9445854497302812360920) (lf 7600770210677578252312))) (node (node (node (lf 46731190542357) (lf 7600869293167915466782) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 90170758299674) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 891803990382395406) (lf 17114587295) (lf 17114587295)) (lf 3227925)) (node (node (lf 160532187676709) (lf 8855364991469339918380) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135754527527676485877828) (lf 141301337702474) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1958123) (lf 882795691481792538) (lf 1958123) (lf 1958123)) (lf 3342667)) (node (node (lf 131404458746023) (lf 8855419042361449857082) (lf 131404458746023) (lf 131404458746023)) (node (lf 50033618231379) (lf 134148203429896) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 9224317882944665042980) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3441021)) (node (node (lf 135801968418983) (lf 10804641800) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885015) (lf 115454223958028) (lf 16711885015) (lf 16711885015)) (lf 140204578660539) (lf 6420178592157042720796))) (node (node (node (lf 14429905055) (lf 9150422816960100646942) (lf 14429905055) (lf 14429905055)) (node (lf 1056831) (lf 141303619682330) (lf 1056831) (lf 1056831)) (node (lf 1777873) (lf 107757106135054) (lf 1777873) (lf 1777873)) (lf 3490077)) (node (node (lf 12215238823) (lf 7896134300734210031662) (lf 12215238823) (lf 12215238823)) (node (lf 12175328519692063703115) (lf 1126027460996972648) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129856700463) (lf 1107976775717404698) (lf 62129856700463) (lf 62129856700463)) (lf 3473761)) (node (node (lf 168229171789875) (lf 9150512914241415659596) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135043605) (lf 945847186716147720) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150688575524852891828) (lf 945853783786209330) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 7822122127965194256400)) (node (node (lf 16711622839) (lf 141303753916424) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195803) (lf 882803388063301644) (lf 67626341195803) (lf 67626341195803)) (lf 139105067049149) (lf 6862963500321660567580)))) (node (node (node (node (lf 40134926082057) (lf 9371783744745506291740) (lf 40134926082057) (lf 40134926082057)) (node (lf 16845889723) (lf 141298250317838) (lf 16845889723) (lf 16845889723)) (node (lf 14832853205) (lf 81368826675214) (lf 14832853205) (lf 14832853205)) (lf 1056895)) (node (node (lf 15944730714125) (lf 8043600163634562908200) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 1125991177113255974) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 1071972167417741326) (lf 66528037642281) (lf 66528037642281)) (lf 3309875)) (node (node (lf 1044936280432255142) (lf 7822257256844736544822) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 61028197556295) (lf 91262015356936) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 1107994367903711258) (lf 1974385) (lf 1974385)) (lf 3260783)) (node (node (lf 134702859460787) (lf 9150666037728258162766) (lf 134702859460787) (lf 134702859460787)) (node (lf 12618104422856315822150) (lf 108856617779208) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1144050111280234678) (lf 9076743947946906239044) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9150503874056812068880))) (node (node (node (lf 26939175854089) (lf 8043537107742221467678) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058205) (lf 135250735710222) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 137447140966414) (lf 8523604047) (lf 8523604047)) (lf 3482023)) (node (node (lf 270367) (lf 7600842279266732589100) (lf 270367) (lf 270367)) (node (lf 5839069255) (lf 1157559257807093828) (lf 5839069255) (lf 5839069255)) (node (lf 1117024664621449384) (lf 1098959680723697684) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3227973)) (node (node (lf 12684992677) (lf 9372062982216054931510) (lf 12684992677) (lf 12684992677)) (node (lf 5436465169) (lf 945837291111350280) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 1108019656671526938) (lf 16577880243) (lf 16577880243)) (lf 3424633)) (node (node (lf 65424767508519) (lf 9372081016405773746266) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 1071984262045827080) (lf 1777753) (lf 1777753)) (lf 2056315) (lf 9297870665461944008728))) (node (node (node (lf 1243039678521868309) (lf 9150395795362336374814) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819325111) (lf 97867339808794) (lf 12819325111) (lf 12819325111)) (node (lf 1056857) (lf 1098969576328445966) (lf 1056857) (lf 1056857)) (lf 3408153)) (node (node (lf 98967590600869) (lf 9298140892434703007788) (lf 98967590600869) (lf 98967590600869)) (node (lf 128106595147973) (lf 134151224066122) (lf 128106595147973) (lf 128106595147973)) (node (lf 8389533773) (lf 1044925280483049498) (lf 8389533773) (lf 8389533773)) (lf 3539279)) (node (node (lf 3288702993) (lf 9372026955618059157562) (lf 3288702993) (lf 3288702993)) (node (lf 185823505596499) (lf 801730896981164040) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028069) (lf 1071947978161864742) (lf 139104933028069) (lf 139104933028069)) (lf 3359103)) (node (node (lf 16577388711) (lf 10804740104) (lf 16577388711) (lf 16577388711)) (node (lf 14564368537) (lf 90162369609740) (lf 14564368537) (lf 14564368537)) (lf 9372081034554964132026) (lf 7379409283991684235292))) (node (node (node (lf 117659959279768) (lf 8043699237328807100446) (lf 117659959279768) (lf 117659959279768)) (node (lf 1564857) (lf 882795697723179044) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 1107993268392067086) (lf 1712289) (lf 1712289)) (lf 3178789)) (node (node (lf 57727112241161) (lf 9371765743541136310324) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 1126030759531855982) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666798638) (lf 945853783786012698) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3162467)) (node (node (lf 133603213615283) (lf 8855401037858544992332) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510330785989) (lf 1125991174495322120) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511255) (lf 1107983372787466290) (lf 69827109511255) (lf 69827109511255)) (lf 6641539514444890226704)) (node (node (lf 12416524441) (lf 17247191052) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 1125997771565187084) (lf 67626072629275) (lf 67626072629275)) (lf 2089087) (lf 8043564128240474112028))))) (node (node (node (node (node (lf 581641) (lf 8043600157037493141532) (lf 581641) (lf 581641)) (node (lf 67624193450035) (lf 17247584268) (lf 67624193450035) (lf 67624193450035)) (node (lf 1126021967399051474) (lf 1044943972181000204) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 115457138711704186634747966)) (node (node (lf 84628054252200188107194376) (lf 8043735266125826129950) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548465) (lf 1157555957124677668) (lf 1548465) (lf 1548465)) (node (lf 1990891) (lf 1071965570347876366) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 97318121824421) (lf 9371864822732938641460) (lf 97318121824421) (lf 97318121824421)) (node (lf 5167947789) (lf 939622408) (lf 5167947789) (lf 5167947789)) (node (lf 140203907735759) (lf 891820483057057818) (lf 140203907735759) (lf 140203907735759)) (lf 3342691)) (node (node (lf 133053390700723) (lf 9150666036628746534988) (lf 133053390700723) (lf 133053390700723)) (node (lf 119311307415701) (lf 1044932977064558600) (lf 119311307415701) (lf 119311307415701)) (node (lf 1684415537923153974) (lf 9076743938051301589042) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 9150296708473952649232))) (node (node (node (lf 1207006484530069517) (lf 9371864809538799108124) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 4094124061) (lf 141299189956622) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 90162369609742) (lf 16980353237) (lf 16980353237)) (lf 2105597)) (node (node (lf 121508719730837) (lf 8855355982071061905448) (lf 121508719730837) (lf 121508719730837)) (node (lf 117111747322053) (lf 1157540564901183538) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621357445551554600) (lf 1126027458379579406) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3359035)) (node (node (lf 1532077) (lf 9150512902146787754038) (lf 1532077) (lf 1532077)) (node (lf 100949364644900102929432590) (lf 115454223958024) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584161841) (lf 1071972167417741338) (lf 7584161841) (lf 7584161841)) (lf 3539313)) (node (node (lf 134702591025317) (lf 9372026969911710318676) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384967) (lf 1126008766681628680) (lf 14564384967) (lf 14564384967)) (node (lf 66528306077785) (lf 8560235114981610897478) (lf 66528306077785) (lf 66528306077785)) (lf 5829873772398985314328))) (node (node (node (lf 82209907429036952849055752) (lf 7600842271570151194654) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1564735) (lf 882794047583322132) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 90164919828494) (lf 17114587355) (lf 17114587355)) (lf 3293453)) (node (node (lf 1319069) (lf 7527109346167288709164) (lf 1319069) (lf 1319069)) (node (lf 14362935495) (lf 1157552660871446598) (lf 14362935495) (lf 14362935495)) (node (lf 909419) (lf 891794095046443028) (lf 909419) (lf 909419)) (lf 3424585)) (node (node (lf 91277957943850287122137102) (lf 9298077849736501100602) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 97859890528264) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 801730898591891492) (lf 68727597867093) (lf 68727597867093)) (lf 3187075)) (node (node (lf 101717107957927) (lf 10805583886) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 81365202747404) (lf 8120901717) (lf 8120901717)) (lf 13946306041455445885018) (lf 9150503878454858579992))) (node (node (node (lf 116558702772373) (lf 7379535385880762466334) (lf 116558702772373) (lf 116558702772373)) (node (lf 12819292319) (lf 17247584282) (lf 12819292319) (lf 12819292319)) (node (lf 1827025) (lf 97861501337614) (lf 1827025) (lf 1827025)) (lf 3244315)) (node (node (lf 1368103) (lf 9297996778346138517550) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1157552661676752978) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1639378441600843820) (lf 801731996492808218) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3342675)) (node (node (lf 16174686383) (lf 9298086864632337252424) (lf 16174686383) (lf 16174686383)) (node (lf 133055538430163) (lf 1071946878649925640) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905641074869) (lf 7748515314347014651954) (lf 136905641074869) (lf 136905641074869)) (lf 3506559)) (node (node (lf 8120639541) (lf 141300532297736) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 4966268940) (lf 1794139) (lf 1794139)) (lf 68727732084797) (lf 8043492070646436053020)))) (node (node (node (node (lf 1677860873) (lf 7600896313666168111132) (lf 1677860873) (lf 1677860873)) (node (lf 11585104751533025091610) (lf 141303216979980) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6241869909) (lf 1126008766681628684) (lf 6241869909) (lf 6241869909)) (lf 140204578889967)) (node (node (lf 32437673631771) (lf 9298140884738121613342) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 1157533967026012198) (lf 1515681) (lf 1515681)) (node (lf 15638241445) (lf 115454224449550) (lf 15638241445) (lf 15638241445)) (lf 3506473)) (node (node (lf 128105521160359) (lf 9150566944242804670516) (lf 128105521160359) (lf 128105521160359)) (node (lf 13960323268) (lf 97859890413576) (lf 13960323268) (lf 13960323268)) (node (lf 140203773485231) (lf 1098986069003108378) (lf 140203773485231) (lf 140203773485231)) (lf 3178861)) (node (node (lf 64324987412501) (lf 9372062994310682837068) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 1125997771565187080) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204444672183) (lf 8781541999571487998020) (lf 140204444672183) (lf 140204444672183)) (lf 7822230214356251344912))) (node (node (node (lf 25840603766799) (lf 8855419025868775440412) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107757) (lf 141300532297742) (lf 8389107757) (lf 8389107757)) (node (lf 6376087639) (lf 108856348983310) (lf 6376087639) (lf 6376087639)) (lf 3219847)) (node (node (lf 34636696870927) (lf 8855392010868080934952) (lf 34636696870927) (lf 34636696870927)) (node (lf 116561924391109) (lf 1157560356110778418) (lf 116561924391109) (lf 116561924391109)) (node (lf 136904835899561) (lf 1108019656671526926) (lf 136904835899561) (lf 136904835899561)) (lf 3408193)) (node (node (lf 1925295) (lf 9298122883533751631926) (lf 1925295) (lf 1925295)) (node (lf 122059751022790) (lf 135247849177096) (lf 122059751022790) (lf 122059751022790)) (node (lf 1153054011328954544) (lf 1071984262045827098) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3162487)) (node (node (lf 9002857885867424759972) (lf 9372026971011221946454) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 134148203823112) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 1126030756914511946) (lf 136905775554793) (lf 136905775554793)) (lf 8043483061248158040088))) (node (node (node (lf 114361021759633) (lf 9297942726354516951070) (lf 114361021759633) (lf 114361021759633)) (node (lf 8523341883) (lf 1157555956050935828) (lf 8523341883) (lf 8523341883)) (node (lf 14967038111) (lf 1125990074983677966) (lf 14967038111) (lf 14967038111)) (lf 3490065)) (node (node (lf 1315079681447624741) (lf 9150503889449974857772) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 1126008769299300422) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 1044916484390338580) (lf 7449960523) (lf 7449960523)) (lf 3244363)) (node (node (lf 12819226791) (lf 8043744288718243676218) (lf 12819226791) (lf 12819226791)) (node (lf 16174948553) (lf 115454224056328) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 945846087204814884) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3309947)) (node (node (lf 105015642841255) (lf 141303619682337) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 107756703039500) (lf 8120901657) (lf 8120901657)) (lf 140204713140459) (lf 9372026936926361485336))) (node (node (node (lf 12282224793) (lf 7896044219945569435678) (lf 12282224793) (lf 12282224793)) (node (lf 17114325151) (lf 130852689133594) (lf 17114325151) (lf 17114325151)) (node (lf 1810641) (lf 1098976173398310926) (lf 1810641) (lf 1810641)) (lf 3391773)) (node (node (lf 100067236446375) (lf 8855355985369596788782) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044953874766045382) (lf 1157555961688080488) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 69826572574827) (lf 1044926379994693658) (lf 69826572574827) (lf 69826572574827)) (lf 3375457)) (node (node (lf 1466419) (lf 9298276015816687157320) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 882796790993436680) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513108) (lf 8781541989675883348018) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 6641530507245635469328)) (node (node (lf 12416639157) (lf 141302814277640) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905995) (lf 135247849275404) (lf 52232909905995) (lf 52232909905995)) (lf 8389566525) (lf 9371657643955939688476)))) (node (node (node (node (lf 22541666230281) (lf 8855274910680699322396) (lf 22541666230281) (lf 22541666230281)) (node (lf 16845873339) (lf 141304022384652) (lf 16845873339) (lf 16845873339)) (node (lf 8389369941) (lf 81365605449742) (lf 8389369941) (lf 8389369941)) (lf 9445881521099197104318)) (node (node (lf 1270064576834273307) (lf 9372026940224896368670) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105505) (lf 1157555957258895398) (lf 2105505) (lf 2105505)) (node (lf 1099005867796758692) (lf 135247849668622) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3195187)) (node (node (lf 8560118009301034123428) (lf 9372062981116543303732) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 81365202747400) (lf 1695823) (lf 1695823)) (node (lf 1080995317913600174) (lf 1044943972181000218) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3162479)) (node (node (lf 101716973740197) (lf 9150548944137946316878) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 1071964470836232200) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144050661371822262) (lf 1071964470836281412) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 7600977371862391160848))) (node (node (node (lf 9346855575561) (lf 9372026939125384740892) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107357) (lf 141303216979982) (lf 12685107357) (lf 12685107357)) (node (lf 6376054863) (lf 130849265893390) (lf 6376054863) (lf 6376054863)) (lf 3350935)) (node (node (lf 10551960982613844549646) (lf 9298239969427482083368) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1630279) (lf 1157540566109143108) (lf 1630279) (lf 1630279)) (node (lf 132506789159081) (lf 891794094777647124) (lf 132506789159081) (lf 132506789159081)) (lf 3522881)) (node (node (lf 3288702989) (lf 9298239977124063477814) (lf 3288702989) (lf 3288702989)) (node (lf 130856783569094) (lf 882786895388639240) (lf 130856783569094) (lf 130856783569094)) (node (lf 16443662515) (lf 1099009158747635738) (lf 16443662515) (lf 16443662515)) (lf 3309943)) (node (node (lf 9002857885867424645268) (lf 9372026973210245202010) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577716439) (lf 1098993765584617480) (lf 16577716439) (lf 16577716439)) (lf 9445854497302812229816) (lf 8043492068447412797464))) (node (node (node (lf 46732801155093) (lf 7822230222052832739358) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243487) (lf 91262015512602) (lf 4228243487) (lf 4228243487)) (node (lf 778329) (lf 91264431472654) (lf 778329) (lf 778329)) (lf 3277077)) (node (node (lf 99517413531813) (lf 9371873825534146887724) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 127554154201162) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2056427) (lf 891802890870751258) (lf 2056427) (lf 2056427)) (lf 3391821)) (node (node (lf 1071961176731410598) (lf 9150566947541339553850) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1522266157846528083) (lf 135247849275400) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664576213) (lf 9224443983734231646244) (lf 139104664576213) (lf 139104664576213)) (lf 3473789)) (node (node (lf 16577388723) (lf 17247092744) (lf 16577388723) (lf 16577388723)) (node (lf 14564384921) (lf 134148203331596) (lf 14564384921) (lf 14564384921)) (lf 9372081034555501134042) (lf 6641539521041959993372))) (node (node (node (lf 12215107736) (lf 9297996769550045495326) (lf 12215107736) (lf 12215107736)) (node (lf 466993) (lf 135250735710234) (lf 466993) (lf 466993)) (node (lf 2105561) (lf 945863679390810126) (lf 2105561) (lf 2105561)) (lf 3359007)) (node (node (lf 1384489) (lf 9298239972726016966702) (lf 1384489) (lf 1384489)) (node (lf 1486246156383649867) (lf 1157562558757945448) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 69826438094895) (lf 1125991174495322138) (lf 69826438094895) (lf 69826438094895)) (lf 3490145)) (node (node (lf 168229171806259) (lf 9298086866831360507980) (lf 168229171806259) (lf 168229171806259)) (node (lf 102762974726248130400518164) (lf 1044926379994693640) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298262528114529304756) (lf 1044932977064755250) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 8043483056850111528976)) (node (node (lf 12416622761) (lf 137449758998536) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 891810587452260364) (lf 67626072694859) (lf 67626072694859)) (lf 1153060609606975676) (lf 8043555121041219354652)))) (node (node (node (node (lf 24740957921293) (lf 8043681221830785957916) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845856947) (lf 91262015512590) (lf 16845856947) (lf 16845856947)) (node (lf 14832853197) (lf 945837291111350286) (lf 14832853197) (lf 14832853197)) (lf 1056893)) (node (node (lf 51129237069845) (lf 9371765736944066543656) (lf 51129237069845) (lf 51129237069845)) (node (lf 1459212463857270853) (lf 1157562554328760358) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 62129453998121) (lf 1098993765584617486) (lf 62129453998121) (lf 62129453998121)) (lf 3326259)) (node (node (lf 1044936280432255140) (lf 8043618185729653817398) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 43435743043599) (lf 97859890429960) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211049) (lf 1126008766681628698) (lf 7584211049) (lf 7584211049)) (lf 3285391)) (node (node (lf 99517816152213) (lf 9298239990318203011150) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 945864778902454280) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 9224317900536851087428) (lf 2039929) (lf 2039929)) (lf 9298077826646756917264))) (node (node (node (lf 44531361898505) (lf 6862963501421172195358) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091061) (lf 141303753916430) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 747687700647411726) (lf 6375989279) (lf 6375989279)) (lf 3514795)) (node (node (lf 270365) (lf 8855220876281263800364) (lf 270365) (lf 270365)) (node (lf 5839118407) (lf 1157560357318737988) (lf 5839118407) (lf 5839118407)) (node (lf 1080992018976014504) (lf 1125981278890573844) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3260741)) (node (node (lf 103365905588388) (lf 9372080996614564446262) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436448785) (lf 1071938082556772360) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 1126034055449444378) (lf 16846315731) (lf 16846315731)) (lf 3449251)) (node (node (lf 34638307680295) (lf 9298276037806919712880) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401685) (lf 1099009158747635720) (lf 5973401685) (lf 5973401685)) (lf 69827377979483) (lf 9371765728147973521432))) (node (node (node (lf 1243039680132481045) (lf 9297969747952281223198) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325103) (lf 141299189956634) (lf 12819325103) (lf 12819325103)) (node (lf 729121) (lf 1107976775717404686) (lf 729121) (lf 729121)) (lf 3424537)) (node (node (lf 1026919682631073957) (lf 9372026947921477763116) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 128107132035271) (lf 141303619682378) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389533741) (lf 1071946878649925658) (lf 8389533741) (lf 8389533741)) (lf 3162451)) (node (node (lf 3288670225) (lf 9372080998813587701818) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 882795691481792520) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 1098969576328740902) (lf 139104933028053) (lf 139104933028053)) (lf 3383707)) (node (node (lf 9076653869361651925158) (lf 91270269943816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 91262015455244) (lf 16711885001) (lf 16711885001)) (lf 9298289549712696230074) (lf 7526983236581629083676))) (node (node (node (lf 14362787998) (lf 8043708244528061857822) (lf 14362787998) (lf 14362787998)) (node (lf 1564849) (lf 1157532867380150308) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 1126007667169984526) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195173)) (node (node (lf 57727112224777) (lf 7527109350565335220276) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996997) (lf 1157562559160598638) (lf 5167996997) (lf 5167996997)) (node (lf 13503584176538449985582) (lf 1044932977064558618) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3195235)) (node (node (lf 102266796671155) (lf 9371909871923351961676) (lf 102266796671155) (lf 102266796671155)) (node (lf 121510330785941) (lf 882803388063301640) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827109511223) (lf 1125997771565383730) (lf 69827109511223) (lf 69827109511223)) (lf 6862900443329807499280)) (node (node (lf 16711622825) (lf 141298250317836) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 891820483057057804) (lf 138003542139091) (lf 138003542139091)) (lf 69827243729007) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 319503) (lf 9371765730346996776988) (lf 319503) (lf 319503)) (node (lf 67624193450011) (lf 115459526115340) (lf 67624193450011) (lf 67624193450011)) (node (lf 137453853442267) (lf 1071965570347876364) (lf 137453853442267) (lf 137453853442267)) (lf 115457138711704186634616894)) (node (node (lf 12416393365) (lf 8043744273325080887326) (lf 12416393365) (lf 12416393365)) (node (lf 1548449) (lf 1157560355171254308) (lf 1548449) (lf 1548449)) (node (lf 16242262244) (lf 1098987168514752526) (lf 16242262244) (lf 16242262244)) (lf 3326247)) (node (node (lf 101716168335525) (lf 8855364995867386429492) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344237589254090412032012) (lf 81365202731016) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203907735727) (lf 945863679390810138) (lf 140203907735727) (lf 140203907735727)) (lf 3178857)) (node (node (lf 1482805) (lf 9298239989218691383372) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1071954575231434760) (lf 121510330671253) (lf 121510330671253)) (node (lf 1684412239320891446) (lf 9224317890641246437426) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9297870661063897497616))) (node (node (node (lf 1207006484530167821) (lf 8043708243428550230044) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8389107771) (lf 107762944606222) (lf 8389107771) (lf 8389107771)) (node (lf 14832803997) (lf 91262015455246) (lf 14832803997) (lf 14832803997)) (lf 2105593)) (node (node (lf 120957017759892) (lf 9150503887250951602216) (lf 120957017759892) (lf 120957017759892)) (node (lf 125907840344261) (lf 1157552659529269298) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621361843598065704) (lf 1099009158747635726) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3506491)) (node (node (lf 15772115117) (lf 9371873831031705026614) (lf 15772115117) (lf 15772115117)) (node (lf 131405666967751) (lf 127550328258568) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991730552880) (lf 1098993765584617498) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3178869)) (node (node (lf 103915996881045) (lf 8855419057754612645974) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631495) (lf 115454224449544) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445950812216) (lf 9224416980828165046342) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6198808653873847435288))) (node (node (node (lf 11812470929) (lf 8043564129339985739806) (lf 11812470929) (lf 11812470929)) (node (lf 4228341815) (lf 88520618754068) (lf 4228341815) (lf 4228341815)) (node (lf 14967070879) (lf 945846087204503566) (lf 14967070879) (lf 14967070879)) (lf 3326221)) (node (node (lf 1319065) (lf 8043618180232095678508) (lf 1319065) (lf 1319065)) (node (lf 14362984647) (lf 1157555959406379078) (lf 14362984647) (lf 14362984647)) (node (lf 1007723) (lf 8781541973183208931348) (lf 1007723) (lf 1007723)) (lf 3457353)) (node (node (lf 11879702695) (lf 9371864826031473524794) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 107756703137800) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 7748434241857140441124) (lf 68727597867061) (lf 68727597867061)) (lf 3219847)) (node (node (lf 12416639143) (lf 88520619204628) (lf 12416639143) (lf 12416639143)) (node (lf 5973385241) (lf 1744945164) (lf 5973385241) (lf 5973385241)) (lf 13946297033705294348346) (lf 9298077831044803428376))) (node (node (node (lf 116560313385109) (lf 7527109338470707314718) (lf 116560313385109) (lf 116560313385109)) (node (lf 17114325175) (lf 115459526115354) (lf 17114325175) (lf 17114325175)) (node (lf 2105567) (lf 945853783786012686) (lf 2105567) (lf 2105567)) (lf 3293467)) (node (node (lf 3691323431) (lf 9371783754641110941742) (lf 3691323431) (lf 3691323431)) (node (lf 972891882211819716) (lf 1157555960211685458) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1639371844128178220) (lf 882796790993436698) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3391829)) (node (node (lf 11879686313) (lf 8855419050058031251528) (lf 11879686313) (lf 11879686313)) (node (lf 133055538446547) (lf 1107975676205760520) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104664461525) (lf 8781532982476628590642) (lf 139104664461525) (lf 139104664461525)) (lf 3539327)) (node (node (lf 3825541145) (lf 17247584264) (lf 3825541145) (lf 3825541145)) (node (lf 51133398278219) (lf 115454224056332) (lf 51133398278219) (lf 51133398278219)) (lf 8389615709) (lf 8855148809891132719132)))) (node (node (node (node (lf 2751602697) (lf 7822257242551085383708) (lf 2751602697) (lf 2751602697)) (node (lf 11585104750433446281242) (lf 134151224066060) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6241869901) (lf 1071972167417741324) (lf 6241869901) (lf 6241869901)) (lf 140204578824383)) (node (node (lf 50029859676187) (lf 9371927861033094037534) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105529) (lf 141298384846886) (lf 2105529) (lf 2105529)) (node (lf 16443547845) (lf 127550328750094) (lf 16443547845) (lf 16443547845)) (lf 3522857)) (node (node (lf 128104984289445) (lf 9298140896832749518900) (lf 128104984289445) (lf 128104984289445)) (node (lf 14765654221) (lf 108856348868616) (lf 14765654221) (lf 14765654221)) (node (lf 140203773255855) (lf 1107993268392067098) (lf 140203773255855) (lf 140203773255855)) (lf 3244397)) (node (node (lf 64325524299797) (lf 9372081008709192351820) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406036) (lf 891820483057057800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775308983) (lf 9002902928456405270596) (lf 136905775308983) (lf 136905775308983)) (lf 9371765723749927010320))) (node (node (node (lf 43432789811215) (lf 9150566931048665137180) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107741) (lf 17247584270) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 4966268942) (lf 6376087631) (lf 6376087631)) (lf 3252619)) (node (node (lf 52228882915343) (lf 8855419032465845207080) (lf 52228882915343) (lf 52228882915343)) (node (lf 125358017413317) (lf 1157533969039278148) (lf 125358017413317) (lf 125358017413317)) (node (lf 128108474212521) (lf 1126035154961088526) (lf 128108474212521) (lf 128108474212521)) (lf 3440961)) (node (node (lf 1925307) (lf 9150566945342316298294) (lf 1925307) (lf 1925307)) (node (lf 130855844044998) (lf 137447140868104) (lf 130855844044998) (lf 130855844044998)) (node (lf 16577896691) (lf 1099005860212703258) (lf 16577896691) (lf 16577896691)) (lf 3211639)) (node (node (lf 9002857885867424759956) (lf 9298276023513268551766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 135247849668616) (lf 14430134471) (lf 14430134471)) (lf 136905775554777) (lf 6420178589958019465240))) (node (node (node (lf 1220629) (lf 6862999530218191224862) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 1157559254585868308) (lf 4228309039) (lf 4228309039)) (node (lf 17114587343) (lf 801731996492808206) (lf 17114587343) (lf 17114587343)) (lf 3522833)) (node (node (lf 160531650773029) (lf 9298077842039919706156) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729259986953) (lf 1157562556476244038) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266891) (lf 1071938082557214740) (lf 8255266891) (lf 8255266891)) (lf 3260747)) (node (node (lf 16040452263) (lf 9298122885732774887482) (lf 16040452263) (lf 16040452263)) (node (lf 8855378520966094717072) (lf 127550328356872) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675407239156768820) (lf 1071946878650236964) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3391869)) (node (node (lf 12819292339) (lf 137449759055994) (lf 12819292339) (lf 12819292339)) (node (lf 14564384981) (lf 108856348885004) (lf 14564384981) (lf 14564384981)) (lf 140204578791643) (lf 6198817663272125448220))) (node (node (node (lf 14429708441) (lf 8043618172535514284062) (lf 14429708441) (lf 14429708441)) (node (lf 516153) (lf 141303216979994) (lf 516153) (lf 516153)) (node (lf 2105565) (lf 1125997771565187086) (lf 2105565) (lf 2105565)) (lf 3440925)) (node (node (lf 11678318759) (lf 9298077843139431333934) (lf 11678318759) (lf 11678318759)) (node (lf 1044953874766045380) (lf 1157559260223012968) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 69826572574799) (lf 1071947978161569818) (lf 69826572574799) (lf 69826572574799)) (lf 3408225)) (node (node (lf 32439284441139) (lf 7822347340931912024140) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 891803990382395400) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513076) (lf 9002902918560800620594) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 6862891436130552741904)) (node (node (lf 12416639145) (lf 134151224066056) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905947) (lf 882796790993436684) (lf 52232909905947) (lf 52232909905947)) (lf 114852675792889672658288700) (lf 6862945485923151052828)))) (node (node (node (node (lf 40133852274697) (lf 9150422815860589019164) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819325107) (lf 88520618311694) (lf 12819325107) (lf 12819325107)) (node (lf 6241820701) (lf 747678904554258446) (lf 6241820701) (lf 6241820701)) (lf 9445881518900173848766)) (node (node (lf 1270064576834289691) (lf 9298275992726942973982) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9445588753034933305504) (lf 1157559255793827878) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908841) (lf 137447141359630) (lf 1908841) (lf 1908841)) (lf 3227955)) (node (node (lf 1044931881915957412) (lf 7379535399074901999670) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 61028331806795) (lf 1744945160) (lf 61028331806795) (lf 61028331806795)) (node (lf 1144046262788145326) (lf 1071965570347876378) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3211631)) (node (node (lf 103915996995749) (lf 9371909873022863589454) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 1098986069003108360) (lf 1761367) (lf 1761367)) (node (lf 1117028513516011702) (lf 1098986069003157572) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7822338300747308433424))) (node (node (node (lf 26939175854093) (lf 9372080982320913285148) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091067) (lf 134151224066062) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 134148203429902) (lf 8523604055) (lf 8523604055)) (lf 3416479)) (node (node (lf 122058542678175) (lf 9372026945722454507560) (lf 122058542678175) (lf 122058542678175)) (node (lf 47834058006599) (lf 1157552660737228868) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835670185) (lf 1044916484389945364) (lf 136904835670185) (lf 136904835670185)) (lf 3547567)) (node (node (lf 3020201997) (lf 9372026953419035902006) (lf 3020201997) (lf 3020201997)) (node (lf 5436465229) (lf 891794094777597960) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 1108016358136594458) (lf 16846348531) (lf 16846348531)) (lf 3375481)) (node (node (lf 1499191) (lf 9298276025712291807322) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 1108000964973576200) (lf 16577650887) (lf 16577650887)) (lf 9445854497302006923448) (lf 8855148807692109463576))) (node (node (node (lf 46732801187861) (lf 8043591150937750011934) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341871) (lf 91270269943834) (lf 8523341871) (lf 8523341871)) (node (lf 778321) (lf 945847186716147726) (lf 778321) (lf 778321)) (lf 3326229)) (node (node (lf 125905692598437) (lf 8855419034664868462636) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614661) (lf 141302814277706) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389533803) (lf 90164919828506) (lf 8389533803) (lf 8389533803)) (lf 3359055)) (node (node (lf 3288719377) (lf 9298140900131284402234) (lf 3288719377) (lf 3288719377)) (node (lf 185823237144659) (lf 137447140966408) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576181) (lf 801731998103519270) (lf 139104664576181) (lf 139104664576181)) (lf 3506557)) (node (node (lf 12819292327) (lf 88520618311688) (lf 12819292327) (lf 12819292327)) (node (lf 14564368585) (lf 137447140868108) (lf 14564368585) (lf 14564368585)) (lf 9372081034555501134010) (lf 6715326497336932417564))) (node (node (node (lf 14362591384) (lf 9371783745845017919518) (lf 14362591384) (lf 14362591384)) (node (lf 96718788214909369626001440) (lf 141303753916442) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 1071964470836232206) (lf 1777825) (lf 1777825)) (lf 3408159)) (node (node (lf 22542605918217) (lf 9372026949020989390894) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246157188956235) (lf 1157559260625666158) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13503584177088541573198) (lf 882803388063301658) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 3514795)) (node (node (lf 102816619602099) (lf 8855392030659290234956) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311307530437) (lf 1098969576328445960) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040562678857908) (lf 1071954575231631410) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 6346391609265000529936)) (node (node (lf 12416622745) (lf 141304022384648) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 97861501337612) (lf 50033349713947) (lf 50033349713947)) (lf 1153060609606779068) (lf 6715398554930970476572)))) (node (node (node (node (lf 42333143965709) (lf 7822338307344378200092) (lf 42333143965709) (lf 42333143965709)) (node (lf 1126004373065261234) (lf 91270269943822) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980353243) (lf 1044916484389896206) (lf 16980353243) (lf 16980353243)) (lf 1056889)) (node (node (lf 85837127663781805736280084) (lf 7527109343968265453608) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178125984563269) (lf 1157532868319674418) (lf 178125984563269) (lf 178125984563269)) (node (lf 66527500509225) (lf 1108000964973576206) (lf 66527500509225) (lf 66527500509225)) (lf 3391797)) (node (node (lf 12550791341) (lf 9371846809433940754486) (lf 12550791341) (lf 12550791341)) (node (lf 61029271330891) (lf 107756703039496) (lf 61029271330891) (lf 61029271330891)) (node (lf 7584211025) (lf 135247849668634) (lf 7584211025) (lf 7584211025)) (lf 3457393)) (node (node (lf 134702322573477) (lf 9298276019115222040654) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 1044943972181000200) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 945864778902487110) (lf 66528440393833) (lf 66528440393833)) (lf 9371864802941729341456))) (node (node (node (lf 82209907356971112272592904) (lf 8043555122140730982430) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16980091053) (lf 137449758998542) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 801730896981164046) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 270361) (lf 9297942734051098345516) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 1157562556342026308) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1117020815994978472) (lf 7305649324896429572116) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3293509)) (node (node (lf 1433647) (lf 8043681238323460374586) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 1098959680723648520) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 1126035154961088538) (lf 16846315699) (lf 16846315699)) (lf 3473785)) (node (node (lf 65424633258023) (lf 9372063014101892137072) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401673) (lf 1108016358136594440) (lf 5973401673) (lf 5973401673)) (lf 69827377979451) (lf 7527109335172172431384))) (node (node (node (lf 1243039680132513813) (lf 6863008537417445982238) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325087) (lf 107762944606234) (lf 12819325087) (lf 12819325087)) (node (lf 106390194915959185433296928) (lf 1125991174495322126) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473689)) (node (node (lf 125355869667493) (lf 9372080991117006307372) (lf 125355869667493) (lf 125355869667493)) (node (lf 128107668906183) (lf 141303753916490) (lf 128107668906183) (lf 128107668906183)) (node (lf 7583932461) (lf 1098968476816801818) (lf 7583932461) (lf 7583932461)) (lf 3227987)) (node (node (lf 7583703081) (lf 8855355999663247949896) (lf 7583703081) (lf 7583703081)) (node (lf 133605361361107) (lf 891802890870751240) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028021) (lf 1107976775717699622) (lf 139104933028021) (lf 139104933028021)) (lf 3408255)) (node (node (lf 3825655833) (lf 97867339808776) (lf 3825655833) (lf 3825655833)) (node (lf 14564270233) (lf 97859890528268) (lf 14564270233) (lf 14564270233)) (lf 9372076526007534436538) (lf 7600770212876601507868))) (node (node (node (lf 1253401) (lf 8855364983772758523934) (lf 1253401) (lf 1253401)) (node (lf 1564833) (lf 141298250629156) (lf 1564833) (lf 1564833)) (node (lf 2900074) (lf 108856617779214) (lf 2900074) (lf 2900074)) (lf 3227941)) (node (node (lf 57727649128457) (lf 8043618184630142189620) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 1157560360539963508) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735787) (lf 1071954575231434778) (lf 140203907735787) (lf 140203907735787)) (lf 3228003)) (node (node (lf 1089973376620331187) (lf 8855419052257054507084) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 134704470319301) (lf 891810587452260360) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 8560235103986494619698) (lf 66528440148023) (lf 66528440148023)) (lf 7600770206279531741200)) (node (node (lf 16711622809) (lf 141298384551948) (lf 16711622809) (lf 16711622809)) (node (lf 138003676356819) (lf 107757106135052) (lf 138003676356819) (lf 138003676356819)) (lf 69827243663455) (lf 7822230220953321111580))))))
set_option maxRecDepth 524288 in
private def p25058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1374461862712760a4c14481e903ca227447d80d5027939e63118627127624ac312893d0a8a18a449b84dd11860a4c14489ed13e212242bb813d01aa12ea73bc6230c5224dc312893d054a39d626d89209ce70fec5694e718156201a737c6230c4e24ec312893d08ea11bc2a18545071e24aa3a8c7510e9d39b604587bc9cd711e414a82930099389e23f8e270df539a634280d29ccf1a0c35fc6eb0d7d198e31f86629ccb0a7c539c47f0d72293e3a286fa9423188c144846f052a02ac4038a11149e026c5394dd7892214d46eb4dd385fe374a731c3af058d39860c880d29cbf097c05b424f8782187c0f0824f0afe09dc2d4873b0d5d39761408467016d396e24582b29caf117c72b86069cb3117c3058e578eb61bb272ac69f03253946062823504b60a5a725ce4b080514b624680e0865b110c728832c869b18a41a6852c9403280450182969ca718a42964e51883610741594e4f89a6144a726c6ad04ed13ee28e84fa865b0d1c196847c9c970d841b1853d080d391672282769c93035408e432d85b20cb2723c63f0df11cee31c873a8deb117c33687510ddd18f631e86f508bd3916355875b8eba1d6a6a9cd5307ee3542721c3dd0b6d390636f86658e62199271fca7d14f60a5a71ec48b0561086610c81cd0a7e061271dc4b70b7138e6152838a9c6f028c0c9866f1c6b1cf43504e338a6e121a718c4d5090d08e606a8239035938be24983089c570a941774e298346041c0704e138c5a1b7a706c6eb0e9937d626984868d4b1d74352460b8c36182a6dec61d083209dc05186ad1b771d443364a778c42149c13b871f0e421ac252ec38106c929463988748944b124424346e98eba1ba236bc75d0dad18ce37185530c661caa386c7450e1927ae315870d09c524d60d580e291f31bf423f48f18c52189431188f911ee136c47849278a7236ea361c6eb0d851b3618a8dd481f71b3407d84d10d0f18943118e288c6b18d434346cd81f6134431386250c46249c29b85d50bae36ec2c9859507ca08041cb81b70d9a382c4f5492781f6134407286290c4a188c147828103ba249c24185110baa119c1408295016e11bc201893388f2119c1968931875e01f2497c31d0d2924b62648ddc924f1b3407d84d10c4a188c49385db040224b40038a3c925b37d434c86310e02001c23f84c9145d24a6298856c924f03ec268846f08ce100c29e848691c318a431185108d9b001c512469589923752316c7310d9903ee312862309aa36f42ed85d50402120c29885370a7a14fc49480fb0c5a2aac5528a9f06da373438086310dc21a541ac462d88de11d41c5828904020a54470862d098a37346f0870114a218c434c8173030e02a403448e195fe06fc47040fb840224a407d8aa515d618b66fa8e0d0d3103ee10089291c5603ec31681bf14ee2b7c1fb835906d20acc17d8de48c5b189c3118aad0d2a0d6c2bf8581137103ee10089290502039414781dd124e03ec1ad862d06ad23864708aaa8c5b1a543168add07ee29ca34acaa307ee2972316c6290c4a05d434a862d0e5e16242c385451bba13b449a4927955a23862628ddc81f7080431486250c4603ec709857b126e249c49e84f311c2047c44dc4dd118503ee1cb847908ce0cac16282db01f6299452e84cd1c0903ee072828f0526046c4968add15de27c41fb80fb113524b631486270c4624b4497893312760fdc2768e05154524b6311859f0af62b5c1fb893092530394140828f03ba189c5548ae715ee2be40df81750d2a1a6c31686330e5e1b8c494892d072e0e6456382c505b629bc576859f125d24b65738af90c52189c312847508ce161c1ab859f0a8a2bb449684b905b60ee2494cae715ee189c311847508de0e2c55c836d06ae24a42bd892a9c5b0db470c46858c6a1a12715ce0d0dc138a629f821d0bad389e315867b01a538961b683591c470a8c6e086dc8ca31d143284e218136025270fc5470a8a38760b98e0906b1386e37586e29c2f385c23f4e1988fe0d6470bc7011c2b1c7437049eb800627aa709c6290c4e188c49d893309de2492708c36d054536f66de8e0f88de119c2014e0d8c621c046e64e0b86b605d4704c6e30dd61a6a703c18b1c0303e40684dbd87ca135431286230a7a175c100821d1b7638046de8e0700162b02703c4c91b8e0be47028af906362b2a702c1bf1bbb11fc6ee81749c032aa47008aa29c070c541634e01899a0f946e382f9064228926ffc3031b9537f61818de49bf704940714df98136017a6fbc007001628b26fac1bf02e937ce3188df18e0211fa6f7cde701a61a4c6f6c7450cf537ae6f38de99bba11fa6f3c18b02e519063a286409bcb13246e54de39b661b326f0c18d08fe377e0b98ddd8e02376e38e86989bb30bec6e549a18afe26826ebc6270c4a067c2b74dd59b8e0be247ac47f06361c0c6e882f8917f18a431288f5117d374e17b8dc39b860a7a6e8c6eb0da1373e17e82f69b9b131423f4dcb9b8e0bda6e4c62b0d720a826e3c62f0d99371617b82a31b871b2c6e0c7450d7136fe3138623075a164a6dec47908ce0ebc19882c69b77189c31183b10b2523d6314862509be138447a48bf917e136c45e4a6f94de2b641fb8ae68c5f18bc6dcc6ff08fd36de1d783669b6b137c27089b29b671cc437f4db18c52188c0a785129b5f11e423a82c105c9) (q (ReplayFast.packedGroup 6 0x393a4b1c0bf010a01144a3c65d0e7a192249ec3fb136924ee31286230c52270431389bf0a8a151c4d2806112251a8e3ae86a28deb02f404784330dea028249bc47908de0c2a495c7410cc31bdc3304921958a2b5c18d8aec91f7076c2ca48a3845e028a347c68f11f51ef631486230f7a126445147bd8c52188c3de896a923f0a4c1478e48920b19d4376464b8cba1cf4378463b8c76192a33ac75d0ce923ee5578ab7059e2782478c6290c4a188c44c84db11291cbe3a3872e91bf08246ee48d18c4e1894311852f0b2616542b78397036e061c461c3571c1205c2370c6270c461b8237dc6270c460a3c14081dd0a5e1b861db859285770aec150468f8d1e0b4437046b98c52189431186b90df62702380c13d0d721c02455c04d0f41228e24f88b6904b124407047c9957a0bf456f47bd8936228a3cfc45f0b561cec37847018c4a188c31489c105260a2409e86fb89be237a35cc6290c461ae2370c2cd1589006e31486270982188c4df87cd116e25ac24f801b13d91ae626d84e111b9193e1c48e7a8c7f399c068462b8c7e193a0b7c29302de188c312898f0c522624144813d0c5518c6149828f023917a605e8e3682df189c311898d0c52262423a846f052a0a4c147828902de125c24d88ab0bd218c406a80d7120a1ae405588250236022c3e4869f00a2147452646b98c4e188c4c686291312126c455849912c6125c23c847505260a3c177811b05660e2428e8af70d3f134c6d846318c4618a44c486250c56263a2f4c6230c4e2634314898902de126c4558625131e151c318890482df17a424686270c5212ec311816f120a18944c78629131218c606a862b89ba2342127c48d0c52189c08484ba82df189c3118625131e061c2f4848d0c52262423c829505260a3c14084d70d3e375c2b7852f0a6612ec25c8109009a07743cf815f0182058423f82c9030e1894313857106d2188c3148989131e1374468822b131a11d423386fb0e0218ac31886b90dc20a743de816f128e047c478824f12fa0d5c1dc82db15691ef61b48aad0f7a2a9244ec1bf02bd1a7e3138623131a18944c785470bd2123431484bb02121a664f88003152d17a63138623131a18944c786291312137446885e9092203645778547120917a63118629131218944c784d70c4e26342f48aef0a8e178c2a28af50d3e14f429f853715ca2a9c5788df30d321b840b887bd8afe0d5a34fc4d50c4a188c2eb8201043a11fc6ef8aa68bd3188c31489890c4a263c26b86271bae2a9c3de85e90ade15b40c383690d3e2b941bf8ab7113729cc15148078df611fa34fc6250c4611fc38086310d321b840b98359040217042eb8af48bd3150c3118625131e032c313898d08ea11bc14a828f051214c42998af5100e17a448285710d3e0e240558a49104a014404587c88d3f0da40f28ae50c3211d4237838d156e013c15181930d721a7c31586370dba1ce41ab83c10b55201e2998ae50c4606ac52485591cf625e41b78ab68f7b188c31489890c4a263c26e88d109ae048c26988f115da2b5c279878f88fe378c17a471f853e399c06746c98c761c7a363c9470b82260a347c9e513c20b2c4f645778e421b1a2b8c577090615c20afc6290c4a188c49e89371136188c31489370c4a24f40af8e74867f013c1ca415f8f1e188c313893b0c4a24f4461854711f6201c3de81eb0c5224dc738891f09320f2419f847908de0a4c1448313027a0a6406580d505aa2274364815f020618fc34748c38c46189c49d88070f7a07ac31489371ce2247c24c83c9067e189449e861908f211bc2d584db0e7e248431d86c70f1e39e416a478f8c46201c3de8e71123e005c735878e900f24ac3118629126e189c49d8e71123e12641e48625127a18641498289118639b4403804f00c223ec11581e50b561ce409e863701963952403c807142239b646188071256188c313893b0c4a24f414782890a8e23ec0308e6f035e150409281849187188c31489370c4a226c49e48078c52189c7388e7d0c4618a449b8625127a11e423784db12420c4c2a1892b0712188c31489370c4e24ec738891f09322924312893d09ba230c23a846f052a0a4c1478289027a02ac4038e6d0196188c31489370c4e24ec738891f09320f2430c81eb00a216ac47d873f01aa18ec44e868b02be006c081492b8c4618a449b8627127639c448f84990c4a24f449585451cfe0ac471e848f15dd39fe23784790c46189449e8629126e136c18989209cfb122425c4e718c4618a449b8625127a39c473a4e7b891e0aca738c47908de39c473bc2a5061139c63118629126e189c49d8e71113a126c0f48e770c4a24f430c847908ea11bc14a828f125615141e284150b561ce431b86e71cd61e3c00a87bd0116013c1ba8e7985320c22738c47908de0c243118625127a39ec313893b0c3211d42378295051e0a2414c82a5125615141e284151cf2125c2d587390c6e1b9c1ba804f01161ef40298e709cf31894311893d054a24ac313893b0a8a0a9c314893709ba230c149828f023a046c06a80f30aee2bbc28e814f15ed39de3118627127618a449b8625127a11e423a8293051e39dc24b849b113a0bbc08e84dd09b6124c461892101aa0a9447d85770a8e27c273bc6230c5224dc312893d08f211bc26d89211cf239dc1894e7b8c4618a449b8625127a) (ReplayFast.packedGroup 6 0x17a455e491f935216fc4d547058e0a11fa489c9bd116a127c4b449058b8600ea47bc62502de25142de894091e3002c54e48bd811e231a45dc8bd09de22ea01ec03d07f6232246ec3031419234646385bf11b523261818a1489eb13d4279801a916f001c54748ab805e00c442348a387f622562678dca906b26044bf84dd119520ce0b786290c4a25c427788c909ba25d22b3c0bd00a6079c04245558aaa159c243481b888a185a175c4f909361612174c2e908e60baa3f6c34b083a11f2293c6210a4d1f3631281f90abe16d2055c0c501551ef629d83668f431184232830e8ea7117c48280b48e9f02f41128091013d1c060c5819119811bee299838306c9192e0f583cd08be192c04046e7861e0ab236ac6290c4e0b6c4be46b983d2040a356c5391b7d1a86391864d8dee193233bc16106860102339c52f0b2519be1c482b08cdb14bc32dc489090d18e624889348c6f0ebc03b45e9891e27b21bac52f11a20da42b6433d8dee19ca183c52f090d028e051848685cf123c243406f80de20cc40d80930fd901be0378877011e2562051c48f062501b62998db6807701b423c846f007501b614a8e5d024a01b2037c091011a223a036c47908de0c3c0b7846f05120a54054801b0c4a188c26d803d11e220dc046895c809b147400dc6230c520a542378289003602a441a403d94ca0c0c4fd403782ee087a00dc04d006e18dc33686290c4611e42378313003600f403689a5054a25aa00dc6230c520a24149801b027a237423c8295003a22aa026c01b05260a24380816e8097124c158403b861e262200dc0370c6e19b431286230c52270420c80bd0c4e26fc23c8295052601343d0803d134a01bc2a185471226028c451801d11ba035401d896b00360184025403b8c4618a423c8293052a01343d086251382106405e80370c6e19b403785430c4e26fc2a389130146228c00f816f007a269423a803b1c55028e3148623007a269423c8293052a01343d0866d08ea11bc147804f0146022c1ca82e70f9901be3148623006e18dc01e89a508f20a4c14a804d0f421d3c3368625138208bc20c861908ea0a3c2f7806f009e022c3e680511226028c01d82ef05cf0a940b7801f0d72274406a8015116d028e3118629052a0a3c23a804f01161f34028891308f20a4c02687a112d6006c03680d5003a2372037c5bb0c4618a423c8293052a01343d08625138208bc20c80bd08de119c451809f003e05bc18982a512d6012c1c48381080a2ba41fc89b48097188c314847905260a5402687a108ea0a3c04589d9002e1f3201ec6230c5211e41498295009a1e84373866d0c4a270420c80bd0c4e26fc2378545078a012c4518375003e0a6401e404b8c52188c23a8295051e013c029804a80db188c314847905260a5402687a10c4a27041178419017a11d414780a313a2013c00b804b81161f3201dc24f0c4618a423c8293052a01343d080370c6e1b543368625138208bc20c80bd08de119c01d8299054a05bc00f833d014227fc18380fb142a101c49e403b849e188c314847905260a5402687a1006e18dc3368625138208bc20c847508de0b9c01d801f007b0c4c0b7403b817a11d42378295051e028c027808b071a0e541d78dd70df601e201bc6250c4618a44e080bd0c4e26fc30c847908ea11bc14a82930cb61ce401b891300761f341e681eb010602040278053009a26943d08015002e22dc4b5804b01aa237403682ef007a0e52036c2a51421012e30c8293051e0a240da811d007b150c24b85aa8077188c3148479052a0a4c45586230c4e18a44df806f135a0f0437786770c4a270420c80bd0c3200ec13781e102be01b444a843908be02d401e803913a100ee39c86230c5200dc4898627137e01bc4d683c100961ab431289c1045e02f430c8277007624ec2d3857f02be01b444a8255049623dc095895a809718a43118475052a0a3c13a815d02b622dc46e808b0c46189c31489bf0c3224ec02585aa80df188c314803712261ce43568625138208bc05e8627137e186423c8295052601bc038889502be07841288277007624ec030804d134a1e841e2815d02b616ac45b88dd0097125c48f403b88ea0a54147808a806f1ab433b865b0c4a188c31489c1045e02f431389bf0c3211e414a829303ca29243e685e908aa0f044d6806f00e222540af825104ee012c3d0803b0c52188c1388037016a01bc44a403b8c4618a431389bf0bd20f044d684550cb629243e681e50d5a19dc31289c1045e02f430c806f00e222540af825104ee02d401d89d08bd3188c3148627137e196c52487cd08ea0a5414785e9009e022a2f4c6230c4e18a44df81e50c4a27042a386190e7216ac32d8a490f9a1bbc23a8295051e022c2f484970c46189c31489bf03ca18944e08547030e08bc20c80bd0132186423c846f08ce0a54149828f009a1e8400f816f149a25ac3de8341023a117c0658069032624dc35083810c7219bc3a9809f0bde0fcc4c64a4d88f211d417782a500d117a624b86230c4e18a44df81e50c4a27042a3822f08320a4c14785e90196274408e80fd116d29260f280bd079a01440404a1189c205ba4f8c6270c46074c29d85948d171c8434549ed8c4e18941bf89e58a6615b232ec73d0cb91abe3578276931b16ec20289b493131ae40b7497d891612e24bcc6290c46))) (q (ReplayFast.packedGroup 6 0xa8a479ce1b06ad1d1e16482fb055d1c7638e8c588e8b384c17b473d9c460d5a398c53114491ca618182f48e4f05d4390c69d0da51c760008b748e1f0bf414f470987ee0d6a37bc58906b617ec1f285de8c9702fc32546f588261bd2375c0bd1b79159e1e385668d53189c71d45ab8c3e16aa2d4c61f0b51028605e80a0813f02f404f46078c36181a304c61b0c11181630d8604807f030401f45a78c3e169a022c0c1008901060608040810b02fc0424081817e0202041c0bf010517be30e85ee8cf31bdc33c469d8d521a72334c6a90cd1195e35486568c8f1aa432346678dd6199a322c6eb0c891b6639086d88d8b1cf436247078e3a1ca232ac71d0ca91c0e398870e8c871cc432146f98e8e1c22379c7450e4d1bc63a2870688ff1c0c23f445f8df2117a377c6f308bd1bb6378845e8d671bbc22f46b18dda117a13bc6b304ed02ee3588276816702ec05940438182010a05ac0bb0169206e311881a91e3189c7214677818219da3a7c4130e9d1d760618e5e847307d411c404981920122023c0c9008d029e06280a681530314054452b8c5214aa294c6290a51022e063808a8bf318942fc45b98c4e16e230bc6230c2d16de31385b68b6b189c2da45b38c4e16ca05bc0c3016d185631186148c27188c30946118c4618422fbc6250bed17d631285f48d131cf434446b584ee117c72386b48d571aac13b46b784ee1adc35a471987321b8e1fa82f9066b384c1ad432f88fe36cc38c415f866a1194197412f82be249c0af812f0c4a188c37184d50a7a175424383e5091626d45608aaf0e2f0bf46f246e3924a26d45638acf159617f401d4691899a0bd227ec4cb09f91a1e3ae8690866717f4571415f8c4a188c237846713f613540af8537052b100c2ea415f93f60a544928acb09aa1a1c550847508ce0ee423c832b02be28b214ac46708de100c492871713f6135434386e3123e11e4233832b025e11d41dc86290c4e189431182950502176c2ea8201090602dc25d807d036e03ac4798333099a23c46ee8aa491e30e644b5471793f61c5c07d8a8c8e2f27ec2dd800b13411bfe1cb895a86672b7c1cc8ad2825f24944da8ac706661c5c31184d50c4a14f456084cd0d0e2a842eb8201025e2a346ee81b70dfd1c5e49289b5159e0ccc0978a8d0c4e188c51688f113e214e45508595036e2b1c265871715811b4633d80ce866726d456289250c5211e42378467066628b436884d5159e276420089a912a22662368c12f136a2a34313862313f61b4429b88fa8da327ec4da8a2d08ce11e4492833313da2a8423a8acb0772057e56386250c462b044d484cd02be11fc0db87031bba1bac10086d10bb60f9417c49fb936a28b44928ac3158e2b3c265847f0e061bac3688ac709962b044d483f505f123c64da892511e127b64da8925025e2a344d589f111e11c5e4d48ddd1b8e241417c46fd88fe1bf43a3871709f526d6002800913a926b62668dd49357135434349a188f22494233832b0c4a188c23a828f05022a5454c8a8f153a133418d84d50d0e07740af83b90a7a248e2ea83e51ba9057e0af86270c46248a49ec5c91c1a1b4244ec54111391b8e49286e2913b0c1c0e886ff825603ca026c5fd00991b8e0048a34860f07440c2412f860e04bc24189250c4e188c0058ac70dfe132c2ca8593036e0e5c44e8aa1124e2b0c23f87031bba1bac48286e2913b189c09784830c46002c49e86ff924a16ec478412f825e0c1e00580fb159d04be097889d124e2494313862308de119c2dd840100162b145618aa115820fd418384850b2a164c4ec81b7072e26d44ca430780162b04097892715860fd4562892508de119c2dd8401060e27644ca430780162b04097892715860fd44928ac704021bfc1838ac8923f26a418d8a2e913b04bc3138623134104be492812f09aa247a097c92501ca04bc07d84870a82227248fc00b11e104be49289ed09aa04bc478cac715962b1456789d90bfa006a097c46f08ce27b426a840108ea0ee449280e511e22694097891f132a26ac28e89ac825f04bc4f6c9ed01ca249407d889d801622724f6c487124a189c311846f08ce1a1c29a840500162b1c5658ac5159e29845618ac90bfa167c1fc89b8936b080470540cd831603324cbc9971479268629d893d83aa1652492c69f127a001c4da415f8c4e188c49289a102bd24962bd85811249276628e8ac6937f167c2c347338e3a1cca3a5c71d0e95265e0038a989247248c4cb49ab93562be24d6cac515e20e6457249a9935a26a456349b580122a324d6c32106462b024d5cac707322b9a4d4c31d15b123d626688f48cf711fc527867a934b26947398a68934b0fe41fa8a64932b18a4312801b136616fc4a949518c52189400d85bd1339253e2a288ac8dff132c2f18dcd0b8e294437f491f8c4a188c48f890512a216f44a749938e621c624c6c4cf1ba9262626585fd0e91259e26d816e9277133c1fd82f8923f1894311891f12991d262e4862f8c5e1d22457c6290c4e259c4d8849f115d2276140828f03ba2b1c5678acb151a227455048f38c52188c49d88f29247248c2be899492fb074403e49138c52189c3128912913b17f444e496b9bba2ab24b4c1b71bb9256e70b835a92b31bac371c6e306b524f66fb8a2089fb17f427e493b932e13c44c949378e8e1c5a49acaff15d6) (q (ReplayFast.packedGroup 6 0xa642f48673072e0d546e58ad28ce7006c31486270c46269c2bd867306b224d24cac5bb08de119c20085e91227372c56e49058c52189c2378467080e26c246cc4e509c20bec2f18559003616f42dd82c90c5211bc233828905020abc203899511ae087c08f812712f2121c29d85350f9217f457b44e58ab216ec314862508de119c2728401134a26ca272c5590592131c47c88070df21c3427184e51d020b24489849705260a3c3478bbb0239156648282c90932156428e84dd0bc6136c09784cf11b226dc57c88f908fe1cbc6e882c3099e0c5417985bd14d20b124dccaad058526de2698aad11c1236609785bb08de119c356840111b2134c34f84870a5e1a6246cc12f0d5a189c3118af715ce14bc1fa848711b226e40938f0a8b0717f42c14559920a133c24c85bb0592125c313862508f211bc2338293051e22e450181330a3a137c4c583091de20da473a8401136e0fd46f88ae70e0e153457484d30d3e121c08a855901c539d61b4847908de1894313898b0612133c2f488070de6153457b869f0d31280e2678a031c6f39d42744a0385f60bf418182af1405383e3798806920b383c164847908de241426d8e37061e05ba482c51d15b2131c24c85bb0592125c313862508de119c45c87051be2201c34e87070e1a3bc41b4854d15ba17a420089b7120a0abc17d84e902663c540718dd7030e05cc5514f1585260a3c34f81149c6f131c2de85e315ba17a45698df11c2a38dc1584e0f95660b444f348b98592189c3128913093a126445c4a9583220342488ce1506b1243e09786ad1c1d243631386250c4624344878a9512213c4e237846706ba1002788ca7305393c3e07e89e69e1b167c56e4f0b8c4e18944db85bf12a90cbe19784fc9e13167c2c14f07899611fa509c2c91cc9283650685fd142523ce47984ec9e0b0db45654f03836e1a6c0ba4f0188ea11bc1ae838a9dff0db41aa4efd8ea21aca338c6c90ce13bee1b48ef994e60a8277bc3f506b5256e1fa895a9deb1614779c7331be137a66f481709de30a4c147804b02393bbe54e800313ed3bb6572836d15dd3bae1db82c69dd30edc1624e1f88ea387a773c4cd0f1d387e17782c295832bd42fe8af089db13b423f4a958b7e387a476c8f90df2129a45dc6290c4622ea46acad715820b2c55948d389de23b2460c0f901ea03bc54a48bb91a622ec46048d389ea18a431188d309e22352772c2cb1cc93b8e287861684eb07cc2db40c181821bbc376863b0cba010c13a80849dc3029c054823b00cd3b7e20d84069dbb05942954edb84d202da76cc1fb011528a628e8e7509cd289e5138a2908f9128e2cf84a29daf000c5c74ed599ce3b4e0018b469da33a6c5a14ecf889e0caa766c2c905893b2e1ea808a9d9333a40028b429d3f002c74f4ec78bde1d447264ec585fa3a0a761c36907ca0d92760c1b701e13afe08480f09d7b00145944ebb9cfe377a743c003174529a61cb85829413177c2eb841f1d0d281e5048a07052d299e5348a67052d3ae62cf84a69d6f000c5bf4eb586da154a759c1bf02e13ac62cf854e9d5f2f3c0008b0e97df0c0c17e8bee958b14fc0cb8ac49d5b05a42954eab9cbe0382754cc2b059a2c5a753c31d05e93a961668b4e9d473a6c5a44ea18d7e0a7a74fc00316910d261a482c29d3b04240774e459c8a182274dc2d10e1d3a660fa811a9d2f067c0c04e9598563a4e1fb8db908fe18b470d8a3c9d230e5c1634b6f80022dba747c37311f53a361ab8e8b85920e5c16249ed93da0be216fc3af1cc60b141a382de9ce3002458c42df858a39c416f8e7a864f0c9c711481b8bba175c133881a9d13177c2ea82370bf13a1e11e85f89d0b07cc2da4e8385ee0f941b2836905453a061d782c49cff0c547314e7d85fa39ba1bec37d06c939ee1fe83ff08f939e62ee85f904f2185a73ac70d100d39ce1bf83629ce314f41b34e6f88fe27fe35f8ddf062a27fa736c4d11c7539ae08681c701e1397e0c381709cbb0d242954e559c260d62727c4d105cd392628e84a49c8f052c08580ee9c870dc41ab4e3b8a62196a510c3f7144138de1b483589c5733e46de8d189c470b5c16145db85b60b0a2ecc5db090a1762708c0f7019d38361a282ae9c130c6c15f44f385ea13cc2734e038cf209da6fbc6790d4d07060018b5e837707040dd86b48db31b643774df385b60b126f2c2fb1bc70da41594ddf85fa1e3a6e6ca730e1d370e0008b6c9b7f122c2434dbd831605c26d9c00b1a2936c61f282f69777124c0998bbb01ea037a660c1b701ea03c25ddc2fb09be0abc16484a495d70b445a44acf8b3e1542565c8f308fd2b260008bba958f0bf47084ac58426060a561c2fd155f0fdc6e5460f8a6213442ef85dd0c1e17c414b41a5834a041c4124aad862a1e3a552c49301c52a861f080668483069c07140ab8856090405547398e721d442f74a9782962a3608280ee94cb0c0c530c0350049293e1a4816b1ca5293617e836f0545292607e80ce947b1c2417c8a35872e380a516c3f705860b1418a839714430be47098708942b03d40774a119c361a0a4ffc2c305920a7a4fdc2c913db0c5416149d983a203ca4dac53f060d26a66e182f485cf14c417345878b3e23e4397858693431344398496b86da0d5a4a8c63d0ec9249e16482c2924b178428d84e2923f124c15948fb85fa) (ReplayFast.packedGroup 6 0x3ec26285e30f3e36e44c984fb027e03bc54e814114811e7e3118625090612042ea83e513590c7e31186250906120449140fb8c520a3c1448a8315de178c57a89ab154e06b407d818b1526139448342a9891e122c0f4849d098a120c24086250c46147426d8ad715de178c57a829d8baa0f9417241e9825e127418a81e9063e0a7447982a705850a7618f81e9091e122c24e829d06420c5409781590c52189c50d8a3314720b0c154890313a90c7e0f4848b093a0a741908315025e05643148625007613bc45a82c3054e261c1818a3313fa03f44e841e983d211e418a8e1f025d07a623c846f06120a740978159093a18a4313849709121304164894f11e60c8418b831f062a1314149828f05120a040f48dcd1c7d07a623c846f06121314314879f03d2229445682fd12bd1e7e6e68483090218943118abb0bc62afc1638f010ba907a6314847908ea11bc23381e9118225da0f4c6290c4e186420a895f05fa261445381e9078a27343cf49678e761bb24afcabb114e152c2708e26929f0c84314862508f211d42378467007613bc4c388c185fa289a14ec49d02b218a4312847908de29fc460803b09de22d4490830915660a744c34927956612742628efa9243122c7878ad69183056453f8315025e127431486271182122c2478ad715ba147416182a913ce240e07e894f1165230624e847908de0c2446088f389de259a460c15914fe2acc24e84c50c52189c46088dd95ba125426082c91cca1384466c705100e1a146e080d30a960a82460c49d156611e42378309062a1314314862709122b5c46084e1093f22944c2849f1cc92306559815914fe04bc24e84c50c4e18944038e271b82061c2b88369124e0a82370c36d0541160e7798582845b376c0b84159893a05642498ab3098a11e42378e2f09222b742468ad70a3a08b414ec305140908b631486270dc226144528545093e3c420acc47908de38bc24684910926127424184810c52189c312862302b22bbc55b82fd02de0a741168af10bfa2bd42ea8603130e2614453857b1e0225ea301c6230c4a120c24085d507ca131427782e59b8e0bca14ec47908de38bc0b7848d098a18a4233832b12420bd44b88dd109d908b624186230c4e164c1cb847908de38bc0b78493091a2adc248862908ea1ab41c58ae51dda23cc4bb415982b20a3c149828105fa124c14483031401056628e801b08f211bc717848d0922124c26284830c52189c311861908ea1b844c288a503d2127c4af82e5053a27344608977078a10540ac8aff0b4e164c3a08daf12e210ec18b863c82b307a42fe8603145208b40ac8ec691832aec45cc3691e210a763148627130a11d4237859f114e15141c588070d5a370414e8abc914f18a431389850a8a25da370c6290c4e18944c388a90936262a24ec6e115b2237452c8aed15b2132424e8db90c5a123c57b859f0c4e189445382a711822bf42f188b912d9230656c84c90906120431286231b621752453ca5915da12742478af70b3e124c5428483090218a431386250c46262c45389850bc62794460449d94b22bb456c84c90c52189c312847908de2ae418482fd14d2124457b859f1316229c4c2880709ba12746e088cd053a03642a5890294d32b6455c82fd08f211bc1848a5915da132431486270c4a2a1424a88071bda370447d829f06d222e42b881871c4e034426e849f130929662458ab90c52189c26082c915b228b617e8a03853e1afc264847e93cb137457e88cd023e175a370c6e115f126e624e80ce936f147400d85bd098a1bfa4d8cae509122ba237fc4830c46189c37f859292b3256427646e189061b8409749a78b7a21da4d2c2ef0589268e17d899589921e3a494caf90d5a2b9a489c5ed0d69244637c88f892170e6456548d9830e05c40e88aa2852b14fc312862308de119c14a468f825e0d7e164835f0d1e236457184c9137123664648ae28d1f1a3c1ae82c90d3e03ec52c8a91151e23562648a2c8d1f0b2423c84670ce70cc4161457d8992131456c435d8a7a38c21aac35f0ce615f41aa83e50932006c1ae835f0afa3bba1aec6250c4638c42ec89ab0a6214dc100835d01f62a622bec12f05920b0c272c47908ce1a7c198435d8b3e15f46ee8aaa86ab12641af82c9092e19cc1aa8df1100e11fc70a870d1ba2138c17d82af120a0d7417c831505861a3a1aec49705920bec15786290c4a26cc46a8ab30536268c162839706ba1394569435586be19cc164835505f60abc1af88d9120b2b8c17e8abe91b3241417e8e310a6214dc46c8aba920b38c4298853715ba23662cf87c88ce713242628ae315b21a7c2acc0fb151d0d566e5835f15c61264164847908de156418482b106d20d5456e85e91be22444569435586d2189c31185430b3e151c56f85370b2a164c1cb867315a6385c1aa46738c521894311828f05120d741c085d9121605dc0d7455986be2b8c24c82c9092e18a4313862512fe37c41578e1511aa2acc162839709ca2b4c29e86ad06ba15b47868ade89cb189c31283551dfe0da44948adc86bf0b2431486270c4a11e423784670b76156400d84c709ca16f42f188d9120a19cc184897f08020d7c6e589e515b90d7e314847908de0c244038dc108ce25fc200801b0c4e188c1b4835f1e26164c4bd857b05462af2339c2b1132a244c6f88e1506d2)))) (q (q (ReplayFast.packedGroup 6 0x2aec0d6818b12190506314816f053a05044bf811f09e223aa172c11308f211bc097804d0daa0c2400d86290c4e12e416482d30c4a0fd41e486ad06662ad438782e502dd0f26089847908de04bc02686d50612006c314862709720b2431287c9157a05bc14f82e58b7a1afc2768986855311bc2dd8467080d0a9e09986290c4a36d414e41138c4e18a400d804d09760a4c097828f054e044c36a82a90d3e2ae2153c04d049e0a9c154c04d05a6006c314862709720b242678dcc854f013409786d513c2000c545404d825e0b9435682a700361a3c1a882d3099e189c31282a9009a24d457f82fd0a6622e42b6404d85520b94153804d0792006c34f84d3090e14cc34c43c985520b94153801b0d1e0b4c26786270c4a2bdc2f485330ada2ae41b482fd1e210aa62f1803b025e0b9435682a705a6133c1e482a90a3a36e438184e306062832154c12f05ca0a9c00d868f06a20b4c26785bb08de119c494859f11f237c437c8707094e3ac42a680f506d20fa4554854105510fa60c3801b0316038454243c980361a3c09786ad0c52188c14782810d3e134c24385110a8207744cb803b0c4e18942cf893912da160416089ae854f04bc17286ad15e200ec2fe8aed0d3e0a9c54943758036189c312837485cb0b4c17283c908f211bc18782d3099e225414a8e190036378a1e4c4cf05260a3c14482811bfe281a172c47908de0c3c16984cf0c521894149828f05120a041fa8ae5140e0c0c0b785bd130e14743c78ae7062a0b92199c2fd15690c7e1cb86cd058d0b9626988e085a704bc18f8ad906662b5c00d868f0afa0b4c4f382e5154637c44038ddb0de2392407a80fd01e229fc0db8eaa85cb279c1e48add063e0ccc56b801b0d1e15f41698293051e27c429a8dd715be29fc08e80fd01e20b9447643c9863e2b641998ad70a3a006c347857d05a637c44038ddb0de2392425080f501fa167c0788a7f15be06dc4f880e11cbe2a8a199c6d515660b4c1278a7f003618a431384b9059212ec07a831f0afa1894382847f0d0a1afc06780d1053e0a840c384df09c20da42b889bd0a922b7218fc69f05a50b966f88ddb003606dc16986270c4a167c56e88d90add0b4e547800313cd00f64ab808d1061006e01e8a2f003600f434f88b68553101c1b242a7800e28ca0a0c62502de26042df88f6807b00f423786230c4a120c24085d508ce100c314801b0a220a3c140869f1356243c05b81dd126500f6264803d02810a763148625106900f631184810c52006c2888315119200f44c6429585260a3c144828106060bf450041418c461204314801b155a144200dc295003611d40a084af08f2124c17742958282006c257863083d3074403a41599bda03420a0c47908ce19cc09740fb87ee0d6200dc6290c4e127407d851d0282006c2608ad70606282a00dc0fb0282137c24e803b0a3a07a40ac801b0606282c17e848b091229f455d89e105fa1314382831f0d0a2afc0698e110bfa062c5458abd13e22a7a00dc2c901f6050426f849d003614740f4812f02b2131424186270c4a29fc56b848b09122acc56e892708fe1c1435f86850542034c1b6854915a6267c16083628283127407d851d098a18a4313814115ae122c2608a131565050600d81e90c4a11e42338295028211e423782a706110a5600d81e90c4e189423c8467052a0cc44cf42958c52189c260801b03d2189423c8467052a0cc44b24295893a03ec28e89cb003600ec28f81e9025e0ad4262861907920a542bb8db90c0618b457a82f30bfe0fa437742958c4a11e4237846705a60a641848141866225d207dc01b03d218a4312847908ce0cc44ce401b83d204bc0ac849d090618a4313847908de03ec184829505521254260814100360a741728985114a25c4160897b0af62a1c4f980f709ca2a62172c4c50f9217f418f8904853b18a4313862308ea11bc2c986ad05820e2c4cd897113220bf42a28aba82830b2423c846f0612120c24086270c4a188c23a84db02de13c414e85930d5a0b041c588e9106625cc4b7811f0a8a175c0a08b00853b137426d847908de0c240b784c505ca0a745808abf119a2a2214ec48309021894311829c85530a5423c846f01f60c2424e84890552147426d816f0666180c5604333893a0aa428e848909b611e423780fb061205bc2a1812f0906120431386250c46164c356890f072e26c42ea8af50b7a2562154c2a9052a07a43cf849c8553006c244829508f211bc07d830903d204bc24e84c50c52189c1548ac106660b9626285fd0b7a1f2417242a98036122423c846f061218a423386ad08020aa455b8af505fa16f44bf42a988de119c35684010906188c3138593003611e418484c50c520aa42de8333957e241424f42a98c520ccc4cc4295825e127415486ad052a2b4c57185e315ba12244db8ad686670b0445742a9893a2b7c154848915ae147400d83330912127456b81e9098a36e44c984fb027e03bc2ac42a9893a056453f80fb15661314314862711b903ee09781590c52189c245848f055203ec53f8ad715ba178c571829515be167c49088b2852b188c31284810906175c10085d507ca189c2c985950d5a0e5c0db8ad3052a382c55140fb8552006c24781e9025e127407d81410f3e2c020a0c4c50bfa16f457f86ad0dfe2ba207dc49d02b207a4245848f0552) (q (ReplayFast.packedGroup 6 0x1b2445789530a0a252421e833b0c7900fe23882870b7617dc06480c30172031423d8291018e01bc30d8289120e21bc3c9895710261f0421f8419121a0ef40ad816102ba055c4688953114204947568e53096612d42848955127e25241e68017068200bc37780c10c76026c01f43bd818a204c23882870b7617dc4ab8419045e030c437843f04b2031c3e080c90f26186c05c847b05220ef435b87670e86182c2bc892112a6394c24b892312aa12c449f834107961ad2491c471050e16ec2fb8957018e1f041e685e30b55248605c86b70e4a031c3e080c90f2611dc1468343115e1ad424b83cd0b6e25521dec0c310de10fc12c80c70f8203243c9861b08ee0a3405c81e703be07ac0f188a1123a255447f890f12a60d0c49085b711b215e42c7894b0c1625341de89509243125c25b8527127e1c8c1e5863c921f11ec14884b31ca5243623882870b7617dc06180c500de0a24483846908f60a44275852b12a613bc19889488177010c31d80ba816b077c70180b48513030c06285c30b7e0a22483c0c3018a16f4097c12f10e9241614382910279240e531830313f123de1cc8e4291e7133410483fb127617f449e48ef80ae0a8a475c211030523a61a389a491cf07dc03088e587b6022a470c4d30a290f161e285450b4d23763098e6d0c2d236e1df843508bd23660fc85650b710d1e1628347058d19f637c867c91af0da4034445388a6184a2bdc25b01c615ec41248d386de0d62466c4c5100d232632a86808167092c1068df70165230609b80ce917f053c28a48bb898a28a2026c5e3009918de06180c70c6d22e62f18e36916f197435748b5845e17ba2e8c5d10c2922ce0fa81ed01e122be0b083430a4d22b60f583cd0106251c02148a987a20ee2453c02d04aa02d2452c1ef02c603ac08d489583d6169a12fc00716dd01ce2a08073030a097c05b83ab112901ce2a0826500e602dc44ac44706cd20f61fc8358906b0f5c1e782c49067166c2ca83a30b711fb6230846d06611c2e35f870a8a2f0b1c28a851709a211e21a6c34d0692394a3e4c2c3058e0f44177479f83ae03ca395c6570d811bfe24980e08d5b17d42fc8461083e185c2ef41238902048c06e43238d5a1bfc19083231ad11bfe6bb831d1ad91b561368453016d1b460f880f08d9b05340d946ad98d6318c18d8c648d53042424680df02423a7234fc2b706b5174e22285d30c251a661ee83d900951a3e2ec85df0a6217e233cc44f04ce184a339c2610c250afe22082be8cd3113476d463f8bc6154a318cefd0bdd18a61fa83588c4f038c0fa80de8c4b0b4414f46238cd21b4a30cc3dd0b71183e211829686230edc03c430d862211b41864603889e18522ffc2cd053d17a62278ee28bab12dc08e457d828e05ac077451989a6146215fc3d1057d15ee0f782328aef11440af8331068e01cc162455989a6053c2ac850304ca02da2acc45108a61462119c167046606ca2abc3fb0b91153e16085928a930d6432b86e483d3030c06381e8871b0e2c31c838c8a2315041b14503829e03ca27dc60d0b2513d62898519149e03ba278c39700fe06dc03c44ed8a7e060a272c2fd05e905fe0cf817e898314fc0c044af8b1e3a1224fc3d30b6d117622c845b08ba16fc1268ec6893b0ec429c836288fb07f435441e583ca151c2d344798896099c2c8861288eb08fc2fb446f87c207fc04544678a0614aa200ce530a560fa62fb83c989a20dd671d85f8807319e431e803901650d7e1f085b886ab123406e43338aae08f424384d10bed0b7e20e842306c9043608681c901e1006e00d82de865b006c30742d3803639ea15fc01b0fd90a9e00d832c853b006c7284297803611f20d9c01b052d06c60d9828303610a4e1cc82be851f383c2a74289807a2232127c1371c4d04be0478818824b239447385bd11c5044e35f872a809b154c1ac8e1b0e5500ee31f82a0803711e4237830f009a00ec16988c900760134097811300360492097c03b054e006c026803b0592049655f8a0305a5006e01d804d025e049400d82af05921b5457a82d309920a4c147824f0266037c07a811b05021a7c57e424f8076013409786d515ea27dc16984c9100e1c34273851d15fa00ec026869f00062a72092c03b009a04bc36a82d3099218a43128293051e2a2408e829d114a22a426e86d0822700ec026801b0c52189c164835509722bd201dc333007618a4312862308f211bc233824f08061764092812b051225e45378331022622ec41984e109be2672199c47908de0c3a172c3711c310aa621f82591cad0a9e026812f003618a431384b912c20d7c57a429d95ea27dc07e8a88852b06346f4428191f21be4724424f80360d720b7c5371c610556410887b011a25020a0c7d1107e024441e411389ea22fc31484f511a50136097804d0daa0b4c14a816f022611e4237812f009a1b54184803b0bfa16ec233815502821004356899682ab05bc089847908de04bc02686d5061200ec27586290c4a0a4c14085bd130e13c40aa88ee82df044c23c846f025e013436a8309007617f400d86290c4e12e416485bb05a6119c127816f150e29f435682fd0e1e100454086bf07ea13b44bf42898c52189415388cb11b6136c46b416f85ca0134127811308f211bc09786d506120b4c14782890552050417e87c90d5a27c41998a9f06ea) (ReplayFast.packedGroup 6 0x14aa060c0b5011a064c06480c30f0200fc05c80c5050e11ec23882910182055c0b088471112119c29583f309d61424283887910fa01bc3478341087617dc304860b12a1030605a808d032603240618781044a12cc01f847701721adc35782770eb2197432683eb10f2030442b820b111611f42a1855f0c1615ae2f7888c841702d404680c30182215c25980c90f0202e40c982250d5e197413b864d07d621e41f988890d561a9435b8759050e11c410585f90ad6105444240c1817202d40468193044a1abc32e84b300a20304042441580a60034042420b816a0894046803f01860314305888d0bde151c26e854310ae050411c816d04150fce23d8291096a394a1f5c01706820f160428273813601120c9c0c30c42187c444890f1115030605a80c3011a12cc064800d0f0102d6259828d0192030c05c80c5050e11c414880c70fca1dd412580c1106217e42a180b50abe1574400806b105208840f18055078e271c0a187f1121e20b40b086af0cba38d40428193002e032c2ea881c828700540ae88b7010902d62388287018a030441885f70bf214c406187e5049612cc23d8291105e056c729882d04e6173405a8221100215a424340b5818a03243ba8161079a07ac30f854301861f9423480b904fe1adc35587430d0e16ac44a8499093615e440e87f10c2e0fac05a802d005e1fec2f48826816b13ac06180c50fca02e405a8143100a0f143fd43eb818a030c3f2847708f610f421c882710560b0417643c5851a0a44075838b8e620452139c0c5018220c4238828702ab17dc2fc853102a9056e23882870bee17e4298814502ab13542ef414588d209fc2e6866d11b9030606180c50fca092c0648775096611ec2f08227018220bc0f583cd04e617640aa8497028a056c0ab81610fea1fec41685071d5905162f085d9079a07ac30e80c501921dd406187e508d202e413f86b70d561d0c36d87250d0e16a42bc861709d618ec53b882d0a0a141c41387fb087a00bc192800b028905562f081eb079a09cc2ec861d018a03243ba8469017211ec148827f1ca620b40b083430d6e09dc3a1864d0cc205542d48a770af213ac30b4155818a0a4423d8e53105a126440e875901921dd41a183cd03d6187406187e5007e02e426d84d702aa0e2c2f7845f0a8a151c05787050cee020432b8df88717031423d8471082a39dc41442738c3a0314064877501861f9401f8469017211ec148827f04e6184c037843f0716125c729882d02c21474722438b818603143f2843f0c3a03243ba80b9071620b40b083430d6e1ad43a185eb0b550e2e06180c50fca10fc30e80c90eea02e423d82910a5613ac30487610eca1d9c39d86b70b56055c2f587fb0c7a142419d882684e7187406280c90eea00fc06180b908f615e413984970b521cdc3a1875b0d6e056c0ab81610fea1fec4168ead0a0e13ac302806e84e715e401f861d018a03243ba8477018602e423d84710522394c579882d0a3a058424c849b09b6137435b881d0fe205543fa87670e8618142d383c503ca01bc2a18829100208e4152838b0a7606142c887bc8183089c30e85e1018603143f2824b01921dd4259803f08ee0a3405c847b052203042ec806f04e6394c2db85b915e620b42bc85430a3a0584302875f0ece1d4435b85ef03c610544008565105109ce01f80c501921dd44fa8017002a207425b87f0838700544fa40c18bc211dc234828d04fe030430b86130b6a134429885dc8183030c06381c2807f11a4061827f018e16ec01f86130182070e2c6858b00f5030601f8471050e16ec2fb80c3018a03040e18093012217043f541c38b7611a413f86130af2185406480c50d46070c1f58273011e1dbc1a1833b102a141440643eb84060f340f58471050e16ec2fb812f0c3a0fcc1f580c90172031423d8291051218f424b87411ca6169c2f286b50bce023c3b781611029179e06480c30efa058443841c388e20a1c2dd85f7025e080c234827f0c2a184c2bc85e703851a8e06180c510e6023c40b412f8186031409745e781920314139808f04aa1dbc3fc83430a0e2052139c0c901861df41a1833b10e2141443442038186031406387ab011e1ec20e1c26f04e60fcc1f580b9079a18f43a081c2818316ec234827f007e184c2bc8471050e17dc06480c3017211ec14880c70182394c377820310de1e4c4ab87c112aa254c30e822f03d60f340b085e70c56198c35b80ad040f19dc04d80808407032406180b90406081c259808d111622343c086a311111bbe06480b9018a031c4098831105e1dd43d6882d0406081c351c61d03d60f340b086b70bcf1d0c0e1c5e30b4d03062dd846904fe00fc30985790c2a11c414385f70186031424b80c10412080c10385e7038620bc046888a838712cc2bc80c90172031430f81eb079a16a439b873f0e861a8c36486b70dde0a243da808d087a10e43ba88271056070c0ab850f0b221fda3dac4eb0192030c3c088af02ae222428388468ddf13ac06480c30c7602343c088af06762224282887c8c7713ac06480c50eea22bc19d882d0a0a209a2f3c471050e16ec2fb80c3018a182c2f388308c17023420c888c8967030c06280c70f6a02343d642898c3e07ac1e689670b51030627580c9018602e406280c710de1e4c4ab88130f82255430e841903d60f342d4873f0e82))) (q (q (ReplayFast.packedGroup 6 0x14c2198203007e02e409785d908222bec28e8af301761a8c0f583cd0d6a18f42f687410b5502ee06480c50ede27d400b8015101212dc3f740818192031401e808f0ede01ec40a834302c2030c016806f0c36014c2198203007e11dc14680b9050e11c427586090ec61d943648527092e02d42fb812f082218f41e686a3010216e205ac28708e2134434740818a861d7c3a887650172031420885ef0c7a08ac1e387fd0aca203a03dc0c3018a00b4037861b00a6032401e808f0ede10cc101803f08f60a442958e5309d6125c04e8609025e17643b087650ece104439d807b0d46243c0e187ee80f70324062876f017207ac1e685ab0c7a17b419d86b7101a055c28487f8805b014c06480c5007a023c3b78433007e11dc14680b908f60a4403d88150a56394c105850509fe02743fc880d016a04bc0ab802d067628fc30e860d1cda28ec2da8a370d4616842d1891280f700f406180c7010202ec03d86a281770324062808f0ede1fe41a186210866080c05c83cd01761ac433a88a68177031414384710822206410385f68103014c01e808f08d2031413f80810c2e18542bc853701761a8c06084111032081e2e680b4818300f410183cd03d60324062808f0ede0d0c310843301720a1c238863d0e82169c2a185f908cd02ee06180c700f70e2c0a1807a81030324062808f0ede0d0c3108433040602e4275850d0a1e203401780b501021a8c0a1881107861d4a040c3cd010102d6062828708e210442068819101e02b62aa85f881030324062876f068605843108477017211ec31e86b10e461b5c2938325092e126415a82ed1011014e06480c5007a023c3b78203018609c412c80ad04aa094403787f91006082c1c588150d460d0c00688ac807b030c06280b510de02044a9803d04b20954037820b11c500f606280b51026030c437847b052202044a9852b1ca6027401e822f083213ac06387c100a625541e681eb017603243c9803f01720304037843f0c121d943b3863d0d6e0cec0ab89490a12238a060c47b052214ac0648793018621bc05c820b0a0a238c4a48157087a0cec35a40b18e7216aa04ec28708e20fa2040c0c7016a1f040298955079a07ac05d80c5102603243c980c310de02e4143847102c20d0c058803d0bee17e4298809d010208a447f80af8ad238c204ec0c70f8203243c980c310de031412c80ad04aa094403788ad11c624740a28015114a2282040c0af0686058435a8277013a198404040af82c202ba058c161079a07ac11780c1015f02c405782770c9a198410340c1845e10641a18161079a07ac35a845f015a18ac33b809b0c95014e05d80b5018e1f04062881301921e4c061886f007e11dc14680b9050e11c4137805303ce077c0f188a1123a23fc487838b12a601bc1a1843f018217e42da847d007a15e449f841907960aa2060c0c70f82031440980c310de02e42a185650abe252c01e8417078e18c205dc0b5018621bc01f80c5050e11ec23882910c42186c30e89cf12a601bc01e85cd06ea394a029c0b504e609bc05d80c70f82031440980c90f26030c437803f08ee0a3405c828708e20a4413b8e4d0d5e19840c987510d1224fc02988a1002a159c4a580c10bf216e401e84970962040c4a980cb09ba04f44634053816a09cc13780bb007e014a139c0c310de031412c825100de0e2c48e426f818a02d440980c310de0a1c2388229045e23fc2f2803c80a7031c3e080c5102603243c980c310de11dc05c82771c9a19843a88193127e11f4060894b078e014c04041938cc219341e583ea8183150c2ae803d083217ba05dc0c90f2605740b088a1121e254a05ac03f0192030c05c80c5096602d404682250f0202ec22a845b08b20f1c1e183cb079a22144438879111603040a1806f032609bc35b815d02c220ec1f9888884df11dc06181e703c620ec42b856508f9064e23b828d01861d9c3ac86070af216d42a1855d0ad5050e23b8469051a09fc2c585b711ba16d2060c0c3018a091c1268861071601ba05dc0c3016a02340648781044a12cc01f828d0172031414380c1107600540ae81e7032601bc05d88890c420d0c0a1824710c20e2c445849b04de258c022804f00a2192442b873b0d1216ac35c8543019606d2137c1e702ba005406180c5050e0a4400e809b0282021409e865f01961a2c35c414383ce057400a82770286193413940bb8192030c3c080b908f60a442958505041621f4423833b115609244e280ba832712cc0f380c9018602343c0815d002a089405c847b0522186c12681430d6e09dc04d87670c9a011422b83430c122224275852a8183030c05a808d01921e04259803f0172031414384710326030413781df03d6078c430888b10ae243c4448343071601bc2c685790b1e221c21b86070eca18f430585e58abe17e22c6c0c3018a02341c5806f01921e041a1822508ee0a3405c87cd0b6e3a14305888d0bb2125c2a18b030bde1d543ab86c90c7a1804457438b88ee11a4146827f0b1a16dc46e8e84818302d404680c3007e03140608249048e0934423886100de03ac1058889071622342ea850d0bca11a4146827f0c26077429f85dc8bcb183426b84db1b962b822eac46904fe17521c5c0eb051a0a1c23882910bee17e42e681450715175630b86150a0f14dc233c4d50bb9082e23d82910a0e) (ReplayFast.packedGroup 6 0x89c26e86b30dda18f40a087510e7617bc2a185b90fd207ac24d81e504ee1f3c3ea824701aa08e43eb81d3022902b624b8085018a0324061876b0686188406387a508ee0a342db87e903d612643ed80ad018a0324061876b018e00343d240ad818a030c06387a5017211ec23880830cba1bb4207840d0fba39dc3f040818082031401e802d0126032406180910ed6005c3f3834302c2188406387a5007e0a1c23d8471010217e43f58411044e02b4037824d09b61f7405783c707961f8473b87da815f030c06380c50f4a11dc05c86b10d6a1d6c0ef81eb0c0e1f5c3f485791d0902b623882870bf21752042c0c50186031c3d283c3079a1f8c0a187e881030104062803d005a024c06480c301221dac00b87e70686058431080c70f4a00fc05c854301021fac20882270bde1d5c31e83c707860f343f087e30fd215940a187d500de078c22e4081850e11c42fb8531015e11c414385f70082031401e802d0126030c04880170fce01ec06280c30faa11c414385f70a6203243b58343018e1e9423480b904fe185c2e68579090e15542ad87e100d61fa42068055051214745254041807a00b404980c501860244234827f085a10c41f883ef085e1f8c03787df0182031401e802d0122024c061828708e2010411382210fd61f542fc80458ad20cca020c02d007a024c04880c3018a10c4037842f0fbe143c3e982490a1613ac06387a5085a1f8c0a187e903d603243b580170fce0d0c0b0803f017229dc24c87db058202b423c8acd01e6002c54d4017807a00b404880930186031423d82910a56005c218842f00de14143ef4017807a00b40498091008a010406180c508f60a442958e53013a1fac11384110c3a125c064876b018e1e9401f8477051a02e431e845f0dda1d5c34686630d8a17bc2a180810fb6005c16a8299010a1fa42da89f50c1a1762042c5430186031c06287a508ee11c40f58545010a0cfc3f040818a86011406180c508f60a442958e53013a1fac24b80c90ed6031c3d2828d050e02041f987e90f9e07ac2a3801502ba1ae43ea80850196013c0da40458186031c06287a507960f343ed80810fd1010601680c3007a024c04880c508f60a442958e53013a1fac113861d09d603243b580c70f4a00fc05c845706760d043ef87db00a61424040806f0fa61fa4126815703d63912016c03d007e032406180b9018a0a1c23d84710522080c01687d90efa04f402286a303d6010422b8343067621c4434852b00a6142420084eb00de210c097825702ae08bc7224041807a080c02286a3079a07ac09e80c3018a00b43ec841301921df401f80b908f60a44020806f086218f422f87650c56198c058852b09d6182413883eb028a219400a83f3107102c601e8203008a1a8c1e680b90186031401687d9082604f4020806f0862070a020c03d0406011435183cd03d604f406180c5005a1f6420980c90efa02e423d82910162117c020852b02a9010609e803d0406011435183cd0186031401687d9082602e4058845f0cc618ac31e874103d603243be847b0522064c43481e71ca6082c24b809d108616ac0978157006215141f5804110d6040c43241e7818600b409e803d0406011435183cd018a1f6420980b90162070e22f81eb019205543be4193827a00f410180450d460f3406180c5005a1f6420980b90162117c0f580c90efa014c0aac5e7001a0516331862b078902c601e80450d46030c016803f085a0fc41f7842f10da21a4029887101620514285815515c202b630680ac82ab030c160886509322b52056c47708d20a1c23883b90a7a17740568364828b11a413f80c18c2e11a423d832b075a2b42058c02d018600f4217886900a6179c216886d0406011435183cd03d603243be80c50fb211a423d827f092e02c430b85790b521d040c9886505823b3a05dc66d0bf21772058c497005a030c438803d0406011435183cd03d603143ec8413007e0274097822f016215142a384db09ba21ac427886701760502029c47b052214142954045827a030c016803d018a03040228053085a10c4436814300dd04f6061802d007e0314143847b08e20a44310861b0c3a273c438806f10ea394c0a285f8808b030c01680c50fb200f41018477051a0f1c1e183cb10d621b4432814300de02042f38103008a16dc2dc88d90b1e1574427885f025e08ac02881e304a61baa022c0810bce030c43880c101921df4234847b092e12dc41c8015008a1934391852709d613bc43482c10655040e06180c90efa03143ec847b08e2007c73b8866810311ec14880808183030c064877d08f60a441a1834110e22194040c4b11ca5014e01e80c3018a00b43ec841301921df410180b908f60a4431e845f0eae1a34315866300a621c4729890f096220e4432815d03ce0faa029c03d0186031401687d9082603243be8203007e11dc146828708f611c428d816100a6150c2fc85b9025e125c26d84dd10ce0504040886b0176213c0f183eb1cee219205dc28708f611c4148813d0626123406a82a50979020606180c90efa0a1c148854b109e04f406580d5107200540f3810280a7030c064877d018a1f641438471116a21d42fc855d0abe21ac42781e3082900b60168471050e0554029407b89aa1a3a029c0810192031401e808f0ede01ec40a834302c2030c016806f0c36)) (q (ReplayFast.packedGroup 6 0x14e187898080a313ac00b8a63099203243c98e05077a295c0ab814f0249011600b890308f611c418789828083121400b8a630992240c234828d050e11ec238829104fe14ac53680450c2e1a3c2fb8a7900a229c4299804080a3031400b8a750bfa240c01689c908ee0a3406485430bc600c42da8837138226ec3d1895d044600744e1851f0b421bd2022c29109920a34143827f0a6e14e453c804194ce00fe1fa8dca8063131c45c402d802e00fc020802d1206173423882870bf200c439889f9026e294a018c017005a298c26485e11c6d00b6020803f08d209fc037802d008a089402085fb007e00c40618017139211dc14680b9018e13ac30684d114ea1774241853f0a7a14c42da8a7100a229ac2cf85250a46222c3dc88970826135c47c872f0b0a3c2412381df085a0f0c35a405194e2089428d80c90186031c24b84bb097201ec029888b0f72216c3c2841300a222bc338809e80f7125c52d828d050e061c11c81af035a013c0848a5700f606fc26c8de880f70324061883f0eee01ec45740538192030c0638053111a1e1c3dd885d115e014403dc723067a1d3a029c477018611c426d85470a8a214471c8854808b00fc02280c3002e0a1c2388a6300a617e4040807b10cd020626882fd05ce297a03dc4d108f611c4173830880a7030c018847b08e221d426d830f10cd0116020803f0062005c234827f14da185c28e8a6b09aa14dc143847101750106020803f802e030c234827f14f2011401f861500a617042df888e80a7269c437403f8186005c53c80450bc629c401884db08d211ec238827f007e01ec4378867108616f4029887680f711a4061847b08e209fc2e085bf10f6211c44780538c261434029403f8186005c53c80450bc629c401884db08d2032423d847104fe02042e085bf0f0221ec447803f0c2601ec43e40818186005c53c80450bc629c401884db08d2032423d847104fe21bc3be88670b7a00fc43b88690c2601ee28580538a5e028a022c0c3002e29e42638471050e17dc018802d139211a4146829104fe223443a84130b86089444c8613008a014c123820510c6296c2c887bd14ce0fd45314053818603243c38161017209dc19e80a1003a007c71b4045818e030c3dd81df03d6218c1c588968063005c06180c9050e11ec2388291006217dc53c80450a56014c44688750f0e170c44c820b013a00fc4264053852211ec0618471050e00c42fb801714f20114729852b08d209fc2f18a7100f621bc2de805310ed01ee23480c304fe17042df888f00a7184c27f866c808b21c444485c1112500c601680c3002e09fc0188041008a082c43f850f00f617a2022c0410062030c022884500a62122022c041006200b400b80c3018a0a1c23880c701021344048809d0f6e224c02285f8813b030c23d82911ca6141404e88828123134430680c3139211dc14680c901720a1c06385e1083208bc2ee853f0a6216d453880910a0a21a43d9877f110209240ab81eb0a8e09dc0428852812308bc20c828d0192030c05c8287018e1edc4388783112209240ab81eb0a8e09dc42c8085867a0212040c041006200b400b846904fe185c03dc53700f61784233407b94da131406180c908f60a4429587830bf613dc38a870d09c6007c4fc4041850e11c403d4031805a005c1438471008201ec06480c308f60a44040852b1ca6082c50c80910f0e00c44264091850e11c41e440818192030c3c188930b9a020401f8848810311c414380c3112617e406487831112031c3db85fb018a04fc0408a6d008b01142aa885900d601445214081898a13e438a870d09c6007c1788be48083005c0208a6d14c60c8450c40418bc217642dd801708ee0a3430684d10bba14fc29885b51432030c00b8a71005a2724064808100821df443880310416210a040c0c901861e04444820b115501061178419051a030c05c8287018e10bc0208081067602b410587af10960f342a386b301222102056c22f08320a3406180b9050e031c3db8891079a151c3598859012336ec042c1af009e027a040c0c901861de41058782808308bc14680c901860a1c12480310f0a151c3bd81af009e1d3c01ec66b0d4a0832016c01701860314064847b05221f643f2876b005a1f9c2958e53013a1fac2e08a790bb2082c2828040805b030c06287e50fb2005c234827f005a00f43f585c114f21764037c5070c2d00f600b802d14da14740ad8a6a805b03140618017005a00f43f540418fa61f7c01fc031143100f623882870bee13442fc80c50186031c3d280450aaa1f543f0806b00aa290a016c51b018603143f287d9002e11dc14685e10b82137453c87d10bb2183426885dd14ea120c29f85310b6a29c43f485470b3e1f5453582390975005e23b828d0192030c05c80c5050e11c4063803f007a00b404980910f4a1dac00b87e70c4205841a18041010213ac042806f016a09342fb86090fd61d7c3b1875b0822089c3a886c90d6217bc29383cd0a86125c2dc87e8810b02042758041018a00f401680930192030c048876b002e1f9c1a1862101720a1c2388085015a22bc391863d082210343f587e10bee17e42e68554815b00f40168093012202140408041018a0324061876b002e1f9c1a181610c42031c3d2803f08ee0a3405c828708e20a4424b80ad0af218342fb87eb0822) (ReplayFast.packedGroup 6 0x1c22292c3f70e8a147e1b680fa88af115c6fc45198c8a1a0a286ccc109ad14261b682248a0f0dcc112450589920bf477244ff826e39a227dcbe109262f6a27cc1371cc113de182889a89e70c1477244e587f20824205c4c70c5e102a138c6f304e113860048c1489bf002461544dd829e024204bc0970cce1a6a26cc68509af062406844d1898e237a259c59d094d12c6263847e8627062418944af81e607bc077449b830e034203fc07f00b9126607780f3038e047223ec0f9152900be1b6802e88ab11fc6dc88070d7e1c0c6f68455053d100620084e688eb001458f445f83b603c222ec8c900b9116e0c6805c886f292421b829e88b3132451044578e560a8a22ac9b909cd114e0e98596887f0db41b78cc8887b0dc4565443986e20fdc2648e18886f137c252443388863b7a0aec9fb02b910c635f8e1b085f3a341504281850230f220cc0f901ee2c9a20bc1f90b71104e1688412882b29cc058441381fa00ea04ac099012910463838552872b0f3c1ca402d8bc6131c016440f81ea0342206c3f50099102e2f185c68813034c202c4e908031c0c33f43f3800a2c921f8c1b71bd10fbe135859487d7096c0d943e984b609721e3c483078d0f2e342813f142a03421e4c46d0fda1f221e3c39d106a0d8a1e2c08700e203c407981630239097612e80f2877b1184231839487271b041504391985e30d418d8c2c871732242cf8c82867f0d8c19f836686eb03d40688ded11990d7e06380c500c50cfe20d8394867b0344116c22d0d010cd6135861486671a1434e8170865f062c0b8432d859a0b2c593432b87ee0bda189c6830d3605c60b880d0805f062c1ab802f0dba37b46e080d309c20a8a0b8c0f51d8205c2184c1d303010bce2648a7314990b560e88180855312ac2cb429180160962145c39d05890a260058c7e8503000c58c42738d060342138c59d0aa109be17e82f284db000c592425f83163aca12cc0031641095e1d0836284ab0b2c75c4253843a02ca128c0051635092e20d8296847f1b0411f424989922b0a123c3151dd508fe76682a084730e4c23583908457395417b422983160342112c4c905fa226a111c369093908861fa82fd08fe374435f8df11c2a0bcc34f829e841b131c2648c9684170fd42678e18840f03e4165803a840b08241fc8e0a8407101400841ff899213ca0f5c4c50df9079e265858283cb131414041e38992377a0efc33911b5070e248857a836b004419641938a6639ca0bfc4d11c65057626484e482b7051c5464041879a010208cc48f0cdd045e08c828b022d055e004825e82ab134c45f41458a6e13ea0a1c53502fd04f60a78518825f09b4229412587ba11f208ac1ff06bd040e1e984ae81ab09842e940c1885211d205dc3df1db102e62a08184816b124c15740b38a82060a058c2d1054102be07880f3020e041436640ad847e028e21285f6813f22cc0c0409d88161184204409183b603ca042c53b03aa0602040c5350ae501ee2228614808307ac2d4402f831618cc1ab402d900e1bcc2a940298b9636fa00cc4cb065d005e29c83ad06cd00562fe85888023004402080c5002e240c143847113f2006400e8821101600542dd85c10bee208a00cc0170082032448187910f320054064828708e216ec2e085f70f39005600b89f9026e294c014828708e20212008c029002e298c2648903005a27e40088a7908ce178427487110c8a374417a8025005e2862008c0170032294c00880410052240c234828708e209fc2dd85f7002a01ec30a84d3010101ee03d89810b86263a040c017120600645298a63099238dc01480170bc6289453840158b7611a413f8945118a227c03d80d71bea1852008c017008200a4481828708e2031c00880150f7e1f0c040808594f2135423387310bf1004606480c70ed200444ed4081850e11c406385bb0b8217dc3e34015802a276a00cc0410052005c481828708e2032c00c85f914e2119c53c85e3120a233a00cc0cb008200a400b89030032119c53c89051196233c2e088c480f71b1c2de85bf128101be24485ad097101ae0a780ee80a712242d684ba80330104062801714c6132448180c9050e11c406385e10bee13a438887130d7e1a140228a5f11f60a7c06780d306d2061c03589db148600644778770808b1354173404188f611c41874029802e240c531828d050e11ec238829104fe00a429b852f0a7217dc53c8a7114ce178c1fa805280531214062801714c61324481802d08ee0a34143847b08e20a4413f8a75008216ec34785310a7e14f42e585b514ce0c3c0378029008a26042098822805329c42f5802880df10cc21c8051866a0bda01cc1bf1bd100a653885ed099200e401489f880730a3406480c5050e1dc43c8879b0496151c106878b010a1a9a014c039128600a4059403994b629c44e4828d01720a1c2d0859f0a8e29ac01c8e0511fa295c35481ac8073092c01c404594e2240c4e480c90172031423d847113f20c3c4a2882313161e7412582250b4200e601c86a70419010600b890308d20a1c23d847104fe17dc53c8613008229c42f18045061e263a022c0170bc6240c23d8471008a170c1878944808b005c2f1890308f611c4029404188d209fc309801714f211c414385f714ea298c14682910a6614d45338a5b07ea01140208017120611ec23880510b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x375215fc2bf06c5092e0c2818107d208c40d941c3890636dc1d7824a801b00340e142bf801a0afa0a4c00d02910d260068348822700340894165801a05921f5c00d07d511a60068752878f003434340af801a02ba119c00d0465006e006801a85a7003416942a7801a0a9a14bc00d052d06ce00681b284570db4115424b801a0b1c221834706c60f1c125438783b603c42cb84ad03fa15841ec85b880a3133c1fa805086bf07543984357899a2aba187c077051b07c404542878a322982116c3f71bf9080e1fa82f683d3133c37140c98a6e165a063c18b067903162648728813714fc10e8184811f087405c400d811e00340f4809b0002023e00681e9011d030e2698dbe803f03dc068400d801a007a04dc003143d023e1c389d2803f288c00089de801b1d8c0068637145600044f14011831208b2006c01f001a05b406180c700ea06dc047820300222ac42648607013637a2008c75f003e030c063807500ee0e5c0db80c506de0d5c372869d02ea0804008846908e2100a062c0c5148e0bf43078a42818b1324523409b948a062453d408f82da1d9200fc0c5018e019400f875e801b1d7c06280c7001a019400fc35f06d2061c06180c700ea01dc0db839711850036006876113ad00360b68287051a06bc2388477071e1d7c0068a71031a0dc4064878d018a1ffc23d847113f2007c1878900801b1d7c006818d013606342388477071e1d9c04780c508d211c420188288ecf11c423480c5018e015404784030f59023e1fb8ada801b05b4143828d035e11c423b838f01920314063808f06e227bc04d87a9001a1db204dc09b141d023e06180c50ffe2154047808d1c391d7e3af89e88ecb123c347820388d2080a3b1c009000a274a3b0c001142d1d7e0008a30870f000400389dc870b0f946e54113870a0e1c14b40b18162044c567475b8a76060234cc1670235105e34c812505b6105c37f47598a6a3a5a211c423071d1d5e08380f08eab0f64550465385ee18b43294081833e124404047538dfe08cc071473f8bea17e41fe84250e7d145e078816301e505ae0a580ef02d6145a3a8c3d507b60d8a1e9c3d3082d14b6084852c84cb099403c4213842613b2192c2b706491c6e24980de838714d40cf81c287d707b41f5454986e215246fc44fd89fa17f438d442782a61e7a054c06300ce109c054474f8a6a060a0a8cc31191a0fec650414982a205223a2c4d30afa144a3a1c74319c633641fa8cd68e87354c1fd83f91a9915de2bb84511db603ca3a0cd59060a2fc239fc54106c91cee0cf849101b91ce60ea859a8e6f0ec40ea807c8e3717243a5871a8e6b15040c047318a760612215c42b01511cae29d853f0c21070e0e1818284c714cc1b2416584c605940d943a5874a022c03a42bf857e0ac2392c2ff05ed1c8e100892c8b8b0fd426785c48e2b07b40f9856e8e2713246f8460f8e12384c19542bf85660afc1b244b981ea0cf21a4c2b1055e0f3c30742dd85ba0d2425c46fd8356209235ac4890d690c2629c83088deb13247624149829206ca377c16b06991bae23c84f48db71a7432446d787320a6e266831b08fe2b2c3618e0905361e3a366c0090d93001459640bf80022d2205ecc6300022dfa02dc0bd017e016a363c3cf0b2d1b1607985950b2e112c19a46b99956133464b46b786d217ba35ac52f0b5a15b22f7cddb0e9605cc2f785c68577201c5658dc1057519c633884cf1a71155629785ad0aa91ace1fb86e50da628f2357c00316391aae0038b248d4f00045dc46a380022eca34fc4cf0e090c7e267831e8d1f14c4718468d989a1a2e0008b68802b132c00a402f86da00ba344ce411c411a1e1208e290365159e34e85668cff000461746778666167233ac001188d19c626684cb1a41159e1b68566885f0db4217466f831608fa336c6e907350c7e1fa831f12b519ae0008b7a84ff0004613420384fe11c4143821f0405100620080ce88bb1174068465f80022e0a32bc00718c9193622586148c9713146d6422d845a135a11fc3330e0900be0c5802f06660e5c11f455b8ab6164a25fc5ad00de12fc0b58e5c802b37c43998014848304ec120463d8a5e18f2324c20902e918fe1fc82e48c7b16b42b9454f8a5e37d2280c5010a1614bc03785ad0a9d18ee2d685928c670fec17b463196e618be0008c56815b15cc056856e8c57135471d460b8a7e38c2304c18d0c7d181e26a87308aab165c2c98555058d1816130861683f315d42b681f9093d18061048e048bdf17840c3857487270da41c945eb983217a60008b368bcf35242468da48bcb06346a545d9800e31fa2eac0011701174e0038d568b9700045c345c389060edc2cb45c184d6143c30145bd975a000464945b780022cf222ac305026e11522d5c001177916a611881ae8b4f001c61b445785fe115a2d0c3731bf1167626687048b2303f426b458f899239f22afc0fd1c9114360c4850c82bb0bf435f8dd102ba0a7a04bc09702e90c4e2af83128b1b13341908dd48b170ecc194c329058d160e266847e8af715a42eb456b9c361cd22b3c6e50d8210ba2afc36f086115762628305026e28a22adc5970aab099c3014525899214922a3c3f70992373a2a2c37106b1149617e85248a5707cc2dc450d8e0a37a4342850c89b313643824059817a02fc02c4041808224ac0414527857a) (q (ReplayFast.packedGroup 6 0xe8a02bc09500d1015616d8614809f0da4027818700ae01542b9857508de02ac3d3479385f600fa369c6d30f251bbe25a86ee8f2f30ac3b9c001168d02360a0808d117918666e18c5083e700045ac4105820a041c0d94103820607cc1ee82c489d30bd47458586855f0bf427442718986164c1388806804700045d640218562108c157401d803a1dcc010881e803b007401187968867070c1d78e6306ba10ca255c4ab0c31192e26484c70c951ea6240851311c2184e22786128f4b300c5f083fb17fd1e8e0a3821103650f4e1e985948bbb120c240821d030617740c385e11d691cfe0ea85c28cf3000c587456b92d615ac4df45c3862204542e142138e7e08f4109442b834210aa23cc4790cf20b1a3cec31d0d611e6e217847e8c3b187430f854c8f33074404f47938d821bd238cc71903010a1e1828137050e23022f3c5e71a92124c6c58729145a367a3c8c00117391e365ce80011901092e2cf8ef4813f145c241809f0495130610984c1038a06ca3c5c00b19a90b660008c3e85170b6414541eb81e203cc07a813f03d5195e32b8d56809b0fd41b8804c8f0f2a545088e428f0b00045b54783800e30ca368c1fb0da11e063c08d8707f635ca3c0c3f707f235f20f5c1eb13f6079225cc1b70971031e0df80c68eff00045c8477d80022e3a3b3c3f70b191d760008b7c8eb70fdc2a2474589923a4a39cc1c9015d01be17e88fb053e0da4164806e80f716b431d859704ce01ea1ecc18b087509d62b7857507b209d238cc23103090e961d2807c8c0f060c119875a887703f40684227844e10ea2fcc41f0bf100fe267803e8b83170430347018a761ce2215c389085509be264826e88d3124c23446b1899e1c6231dc52f0c7519b624487668227122c089463d828e1d121e3c15b078d15b62d6852f091215b411e863c8897165c22585948b7316e424185b28bcb047408b81ef01e50e8e1d18296808306fc0204339867235bc3808d42886b001c6ad43bf974214745cf42b7886a0ada19cc3390312062c66443398bca32fa15bc3bf056e0ce4302c66d0d61111e223875c8b9b112c30245998bba11142eb456380163412287c00b1a2501be35a892500dd0c261c08541057d09a60c581371bdd098618481d30ac507660ea853b06be098424340c99dd23bac1db81db0122117c03e84b704d2166428780c8839307640e481b289fb132c27e40298b9a00a23bdc30311751de616481e4885f1afc70d842e8eef1314466851d13d51a2629c83668c070fe4344883c8a97074428b854b0365032677583b70192180c2cc434985b60d223bac48f08ed009e3208dc1004e0a8c04c88d68ee304dc53246e98dd219621f4c3e90365186e30d8e588edf10a42fb46eb852e118c23282d30a7a1dba28cceeb076e14e424e81c31b6e1464375476f87560d9a3b6c37f04c51dae3ac82750101158e05c823184620fa428b85628ed3122c2b04757875e0a34288472b9c1e2b3a38bc493033a08cc0c04563916606ca23dc4830b2e158c0c0434989160b14161847b09160d22375c835095a23a2373c53d0ac11856247837f0561184615885d189060d8a238c4cf08e116e671481d1033a09722dac2c906da37222d9c19d05a912fe220840688e7054c27a826701e5114e3aa85b2860f0bf4375426b87ea1c5a0a5c14f04d61cac20d814b0c2a1934308846303a6114c75f87590b71052e10e826b02961cac183414b936a09ac20d814b0366065c16a826b0a7604bc309844b12f9106e0e2875687b70d8c16383470886106c41a829684c31214163859b089e098428585d086170f7c1ed847308d61b9c18543eb84620faa1eec3dd0b690d262248348858316b4244852f0ab60b0425f47678b5a14bc31e84250add1d9624684868467096c07180e103de08ca363c3d90d8d1b7e36f862d13d9044e6f985db05b61124089425786f2095a215c535091e15d43a78069046e10aa17ac59f11d905e619084cd05fe0bd20bbc17702f2206a3b1c1cf042e05f23b0c24101c2038c0b381b2823707ec08d475f85fe26a2089c2af05620d1408942ef858a01dc04482ee8ea73b6c03e47378e6e0b2c752473795d634520d6c36300cb0f140338065116606b211dcd07092633620d6c23b03591cc61828409826e1022394c2cb05a22e721c3c48307620e1c24e46eb863a2652372ce0f0aa11b8e6e08dd10de91a8677080648d0f053c37585028af7120c24081770af501ce0398736806f08c412d8036864b0ce4192463788860cc2310c189031a337a1e8c3d1052d010e45786a10085003600687588437086c0d943838a660e0c1b1460f85c638f22e3c447016d13be045829703e2112403e4325886a0c9221dc621049a13bc2df843b1c89010e1a18042875314e41d483668a9703cc13488b300ea01f41ea808b033a0f1212ec0e301c205f412e82328803133409b83030a3a10021accddb1c2a1d2c0b983590a96171a303cb7d05962dfa2e0c2cf05a2358a132c265016d058665d81891a01010e0b080428ac30e0415f45198886106c1bb8297054e3832146c07700fa0f6c14644ad9cc60ebc00d8432866b076c1db82c7058a03cc078833511d212dc06485c10b310cd623183dd01921664287833488f70d1417082ae88670d8c219836688ef14cc1bf82be83eb0a0c0fa80a8879f0f3c1dc447187ea) (ReplayFast.packedGroup 6 0x344027820a80ab034c01c80c70cfe132402a8df11c2a000c1158ef707322d2202ac4c905b637c40018e150bba2d5a01cc7dd018e034c33f824f00aa00e433f80f700060c242678b568613000c382869d0612002c7154309837e2d1207bc67f01ee0ab62d483af083a398a02ac7dd01a6031c02a824f0e3219fc26487050d0a1f0c1568db301f2002c65a8a951a310b7e5a78b5308fa2cc2156c5410702297428883a10756101c23682df05da0ab2127c719018e034c3ee815900ab19fc12780551d3d00e66958d2719f6133c01c405580aa044c07bc0f7099e000c5a28b53166206fc14a40f79a062d5c65e81bf0c4203dc19e424f9d3e0f8402a87190cfe122c184869f00061a145a98b3109f22c2202ac0550e3107e618d86b082b30dfc0c9876d03f212fa063c6bd0dee1f74069867f008a056406387c71a5d0566022853f09aa026c10e81b70306061c50485fb049e03e42d3859f0b0a0564396424f97d2132412747cf99f200145a240c781f2169c06386888f8f1f1c67e46f78d7a034c3ee867f09161a3c37b873f8b4e000c3e38b448def122c30540ab8156064a069c0d31da9088626782208d7b000c5aa462b88e20c547488ef68af7133c2bd45dd858a0e5c77b457b8732256a2b4c4cf1c590abe157813717d901b61f2806c81a715a40698cf50cfe133c17e857b19d211fc35f85ff168515ee0698cf50cfe15ae2678e7c8ad319fc2c78e9e8a2b0bfc44d4495899e08aa22ac201026604c21f0c00316ad09be66a82fd0bfe2d0212fcef906d21ed20f1ce7f03c508ae0058d1c82d30ebc1ed40d39daa08ac33f87db02d208ac24a867f0462034c3e8823101a61e0c74f80f900062d4c0db83e11d1615aa069c0d304be33b4264845517b9097e26a825f0b1e132428287e684bf097c6d940d381a6182a0b4c16919e634a41ae800b0386346a0b4c16919d60d740e18ec882d308ac2ee816904de1c640e18e9e873b0bfc6e58ec3113509be1ae8d270c161f5c1ce41698cfe05a46758ced06ba070c0cdc50519d105a6298868f0fb21f92069c4d50a6208740c1818703da15a40bb857b0336119c133814903660f9409881690266145406983150d06374413745dd8fba3342115c4950dee3b540db867f0e7e132417e862b0f9e33c41b6822b11f60f9436086bd0d3a1c1c2ee8dbd19c917762ee860a8fa7002c68c473f8cfe13244038dc10c562b1c66f46f78dee339c683800b0036341237bc67f0dee1cfc67546f78dee143c33f873f8992201c23f8dc11ba21f4a37bc01b0e7d125637b84951a36002c67944958dee3b2433f84950f16158c0058d1509921f9e22a8be2892b125433f85630c561f7e00585091a3112562b187df0f161f9c24a809b06ba0e723f3c67f0a621f960058d130dc71324371439d9a26348c6938cfb01f20b2c0c5839c8fc71c14342800b1a2a34647038cf88fc3007c5a747df8cfe1f7c6698d070992023c67b81bf0e0a135434e8e3b1b7a34323efc67f0f16026c31584c9100e11fc6e08dd10fbe1f4c01c8d268fbf33ec3e9c53d0de91f1e0df87c70e2500e60c580388def1f4c37b47db9a6213244038dc11d362d5200cc0f900311bde33f86f719da1f6c67346f78cfe1dbc6848cd301f2132438286850acf23045f0425f99fa06fc12f853109920bf447c8df1100e38143978e151b82080414f8e8b0ded097e697856719fa097c69747dd80062d023edc4c9100e370476847d98386348c264845517cd1b8e37188068faf1f5c0df818b067a03e43ea8d228faf33ec3eac1c306b91f4e76a867f0c561c2c3e787d18a1233c23e7c5090b4d1f360008b428e171dbc38547c79bb636f23b7c58f0cfd1d8646686e38dc611fa39fcceb0e33000c5a6470b8036341a344c003168919a623c80ef0bcb18f42f243ef80ea19a403c414b81e614ec0a58832839307240d983ef01e509ce29d81d30e3100661b6818b086209ca00ac0ef01e204fc0db8019146a0052175c0f501de03c409f81b705d50ed601885e305f6378c2a942e385b63ba2014c11907120b8c1708e5b0d6a15b4214876f052e00a41da863a8cfb0edc39f81d88b9f06743b187608b370e2403343e18dc21c2c75c4311876e0c4447483e10b2d0e1e29c849d03b60e1c344859b0b9e121a138c2710b9f11142e78ede874f0674119439d9d7219f406840ab875a0e9c1ce848f06fe07e4055829687b714cc1ed806c8f871504219467f8cfe2d2a1e5c4cb00320f2c38247c18a6612b2119c735046602ca3dfc1d10eb1014e0778edd00a51ef60048c24846308c461247bb8642078a118c0011681060611881808f7308741af445d831211723dbc53d06c51ed61d783608f67002458d43d188820f42224c449052d1ec668d87af800a2d523d6cc39063a347a3d5c3a1052d1e9e1fa83fb19f518460058cf88bb7099403b41e99be6176c1cb831503d114ae2c9852b0b350c3e1d7830e83e3022c0f88930846f0edc03e40a3846e028a2e8c3e50bdd173610481728b530ebc1c085d105650e3e2308463071d0c3e187807c88870e04308441d87660e0420e84431c95030606085f7047a2a92237c51d19310ef666585e319910ece1c0836087470d9c1b0853307790d1655286270b510aae28e8c0483f3123c29981f9083e1db2055c2d705560d1471140959d12173473c40698766))) (q (ReplayFast.packedGroup 6 0xdf205fc53d0cfe1f5437180be8453227400c420780123412055c18b008b01ac25c8502807300e40558045003219fc1038d051a221a7c34282211a1601ac07a85668443133c23f8dd1063603145f04207807202ac022867f0992081c110847f0d7e374417e829f1d4e3aa2110c69f0c8e30b45a4877117c5084e28d8154840f132468e82fd08fe1afc2ff8b5683b333e40d0cd171a32062c1e58321185905760028b56807302ac02280190cfe00e46838d2b099e0bf40ae8d2513fe3c1a0aec06b01ea30c45f38287169900e605580450072343c33f8d3f099e057438887c11a76178c1574039803202ac022867f0072344426787c11a1a178c44e8cf703160684685806b01ea2f8418181d883430dd400a419b870632ca0a2c14f00d6134c28984a9090d03e61d78e631d020d1c31b82c904bd034e6898005169902ae38580ab017f137c68240ab8cfe132417e807b08fe1afc00485ff162d01ee05f8c2c80df002461a405589aa084c1298177011d011666c83a119a600e60f1867e803319fc01c8017003233d4022806f00f601546788ced19ea0fd42678a550af2178c0558ce904fe37c4205803f08e21c1c3a5833706020c642e2824d0c3616941b5854c8157091c67a4055891e0154674827f0a9e33ba02ac48f19a233b45a180fd0a9e33bc2c1877900a901ee67a83f5099e00fc70c82fb06d2396a037c045002e0064668803919d601bc138803901560112037c53901a636fc3b48cf1034232c2022c67f002e006467a804519ce066c2b58ce6808b005c33f801900720114673806f19d2088467a406f99ea33b41e68cf106da0fd426786290dba16d436f4045802e33b46688ce70cfe006467a84cf007233ac0228cf10bc601cc672818b0e622f72022c539091237d403d4019802e334401c867f0032011476484d505ce33c40b784c9092e1ee4672818b07e2170a022c0170032339c33f819b0ede339a00cc01719da00e400c867f008a1f44037867e808b14dc3718cea8033339c245816e802f081c33f822b0032011400b83a1092a051407c88071bda184411487d2828b336c6978d3319fa062c26788071bda1f8200bc017008a00e433f8003048e2d5a022c67f008a05141d080f90992201c6f688c100062c220a2c2070f05011601c8019040e01140a2817e808b19fc01c82070456006402287dd0992201c6f680f90d12093c5a883d91a69093e3bc8ee8808b336c6978cfd031613246f481b70b8605ba00cc22b002e081c00c80390cfe123c29784870986093c022854f05521e2c07c82df0a5e123c24384c301f213640058d17196a1de408c42df900e37b44608bde855334546998d2d04ff0c6c238424f803200e4297848f090e130c10384d50a9e1e0c3ee80f911f21be4127422b8072081c0e58e9e802f005c115850e84e314e424e83b106f60ddc1b38223080d09ae33d83d88457006401c822b002e081c33f878b093a0e0426488071bda000c16f42658d0a1672115c039003202ae1bf849c802f1c641038019007208ac05583ad0a72005c1b1837704463b7a115c03900320eb4145834705a6005a111c4450a55072e0e5867c840f006401c82e31d3d06860c88539093a0ec413840d38a720dfc30a86b505c2064c1b2841f07a1006601c867f01a6088c1e981a1040e00646698d111a1233dc68684cf100e37b41ec8b46803319fc11583ab048e340c69980191a79081e06981a107a600e433f852f04d6334c6888d0919ee133c07c880709b21bc46598563040e093e77482a9059212ca103c3b704fe0d1c2c5808904ca0bba0d0c3d301a600e433f81a119a6344468484cf01f2201c6f6849b0109068601c853b07a6088c069867f034208ac10384cf07ea0d7c12782010bf61d22103cd331a7a0db4042867d030e081c68e422b86a219fc67187430ad2337a0d0c3d3044600e4069867f046208ac26783f5100e37c46f68e1511a602140c381a11c0232da115c1cb04550f4e0698223007219fc1358cd31a22133c1f08cf707a634340c587050d0a007c5a343d387a634421e6c5ad0a5e0f3415443e183aa158a135c0d3044609ac33f4247848e11c21e9c4cf08fe36e470d8a5104163bdc1b483970d6a18ec2f085fb0b8909ae13583e0879b14bc32d85011dd50aa677583b70ab5088e01c82230ac61464683422585fa11fc28286bf0bfe2d3a111c67f0992088c17e858f1a2611fc35f85ff1699076609b8405019d075629d81d5076e3ba415481d88447088c01c407b8a720ec403d8366844719fc1118224875708ac26787e284e30da4138836687431ef466a43098a7212b2069ced30cfe034c3b78db3099214144038dc11d4509fe1db88e883970edc0ea847b03b105161db8ee90b8605140e584aa81a700e4069867f0ede1f7c037c4c91b7201bc23f40d381a61c62127c08503aa0f4c38040d39d3e00e429b843280df1c0c35f806e818f3764159403980722d0c01c827e809f0b6c7404041879a010201cc6bd018e034c33f87dd0072013c39f848f0cfe000c07b8b56822f0fd470c83690f260aca02ace1b0bb9013e3ee80550cfe034c063803906a202740278003022e2d5c34f868505bd045e0278b570d3e0fd4342811716a62d3c2cf80f901a222c40c3845281ef00fc6f2820a809f14d426487050d0a123c08b842b00062d3c5ab8b3101f2) (q (ReplayFast.packedGroup 6 0xecc15382c6860f3aec175c4cf05d50a3e2bf828e809f013c35481e306921862027c01b009d052e0e9814a85df124c1a2409f868e0bba04cc41b013d023604c808c860314ec30341f583f607d212ec14d0f45030621480c084330864260421f899e18ca0f0c0cb043d027e04f825c8083078402042f185e206d4027871c85e30bc402782ed875e0bb416342f1809e10cc29c81550e390a8610487271275013e02783af058a0b2416383150f860a841788c5f18a2133c3af8bc885e31f0c1508785075e0b1c18a83db0f860a8400c866b041224ec36780011bb62d646f38b768543013c00c83af08660b1c16283470192121418a82c904be15dc31b82a112621ed40db8369060231f435c875f17ad097e0a7806b0a0612d412f42a1875e0b1416482c7062a0f6c1a385770c6e24c43da81b706d20bc4345893b0d963704150800116b90bc618082f105421aec360862d0d3a0c1c0008dbd17850c1e6c4817917f50c0649d86cb0d9e37446e08ddb054219247838d6685e300045cc42ed875e0d1c198846311d10bae3358c5e848f14fc123406f899201ba03fc3b1093a01e41b4807e85c70fdc037c06f1c310b860c4836f08250b7e0018b0c85b71d1400c42bd87ee389215dce9300310abe2628baa8537000c59c429380062cda146c00b1d6d087e10f801882ff2e2c0bf8b8684f70c84348421f8016000c10f426d8a7a36dc1d783ff06c6176c14688e504f6171a10fc007043e1f54590422b8a7a08aa12cc5f90bad087e005807b043e001c12c826d00060704582813709920c0c19586cb1bda1064067426d85b6000c46a8b22848f28240c1421f843e0332118c1490261087e0fc824900f507e600381c180062c8a0cdc137060a1c7a0c8c1910a9105b600581c082c3001c357415d84f602da02bc36906a6015a0acc30517a503360018007163d031e00382588187000c589407b800e09b2037c369018d00e607e84008033006401c84dd00de08c406680c3053619fc338807b02ba201c378816d186a2c5c167855e828f0a140b3821f0261033600c82210071030e0cd803880df006401c829b0cfe076c26e8147046201bc33882ba80df14bc149403980de030c14d80190cfe00e40668d1b1a7e34a43d68470819b0554066403980de030c0a3829b0072006433f815903b219c4286816d02c20aba0b6c00116ae2d340698b5082c3123c61d8c31182a0fd41c480c682bb2d3c0008c3282b3006414d80c300de076433f8743184a163466e406f803200e433f829b028e030c0fc8159074201bc267815d1a3901be0b688071be201bc6f68ddb065e05820aac14f084e12642be863d0c2605520fcc039003206d614582ad1cc60c3c0d0c5590aed030e14d80190cfe0b7c06182bd0f62033403584c901ea01ec4038ded118200245e340cd80f6002461d8c3503f230c2061c2df0f620a6c0a382e105be00e400c867f0342030c0358533099203d40da88071bda002461b8bc7026e03320dac4c91a3a34645f1818b0bc60c0c20441a180320a6c0a382e105be00e433f86710a1a06d40d08009187630dc61a8391048d06860d08d1c836b14cc3b481b485c30e8416fc349007109360028b16828f0b7c0a38c2900022d120a3c01913b207440a383ef049a03c216fc03906921f3c01c80191cd607440798517029a1e8c1f781b302fa239c0cc860f01150af66718ce119aa30943ce8cd8853719fc264801900721354173823105360aee15780010cde2d4a157c66f186d0aa60008b4c8537006407c82310cfe13245a28c290cfe36e4321877117bd0a4e2d686c4846f08f42fa42218122076c775823708a23b6a037c06f0702120c159806505f60e141d94207891e04641c482b306960bb423580890d4106d62708cb482c3058411f406f8ed20e040d64039807206d400c8c2b066a081a01cc1b50072006411084dd00dd09c622f81db01220fbc0b1824d8da20472114c00500122c5a037c67f099208a4037422586d215b2110c1b5003219fc19a8c2d09ba1eec68b41b58072088411284df0cfe06d41268d3f0cfe0fd4267847f1baa386c15e8ef6849b15ec0ae41b5803219fc3d784c901f20e6423f86c31c36001436b800912163c141ad836907ca09346198b45186a06d461b424d85963b941788292836b14c42448e47047e061c2b985750b6217c41f481b484530c6c14d82bb06a63752112c7bd044301ec3b7879683b3053c334850281a70c84238403983b2034c01c83350031076601c819b817e00620c0c1890ced02fe1d88386807319fc01c80bf1a0e348c2c785051a2503e629f81d1030226d205fc0390cfe02fc07c8d0f0336346c1838c38833719fc687801904de34dc3dd8c3881f302fc01c80190cfe132407c8cd31a221c14342819b1a0a0884685806b185603d449788c10f49066e6848cd30cfe132468887050d0a23e43978937003208a467b826f1a1607ac2fe81b704960bac2c48d0d09ae0e5c0cd40f98cfe02fc26480390032093407c889d044a09c4382868508fe374435f850519f21bd429981d884e3141468e4225844a345207cc67f0072132407c801884df093c269806b0a06053c16286ef04bf11e4289424f89a61a1a126c4c908fe1afc75d826e83b3076468c818b081e01aa123c18b079503e61d78e8101f20d1c2ac806b05de02ec03b422b87fa) (ReplayFast.packedGroup 6 0x51629b860d029e01ac0a285e4805706b401580cf8efa31c2015c01900560924640402b89aa0d5c0a780ef0a0603d40db802b019d0d5e1e682ff00020d5c5ce41ad835a005c63f8017038300045cd41ad8a7a06b41e581c1029e135429e80170a0601ac0db80f5019e1afc6e8802b0dea31c2015cdd10c8a0c0c09b802a874300045d141c18a7a005c0e08c85074231c20e0c01707a207046c643d1802e00043dd8ba0879b00045d041ad87020dd43b481ac8797005c75743b38a66196a1d8ca730c4900e66c08b8317f200e46bf42af89920aba1d7c3f700dd0eb63948da486370c6c06243ab8db61aca1d3cda70c4a2e921c8c3911a8d07566e88e1b0a4e24ea036c06d097905b600b816c839707540e543a1899a1d821ccc3fb0e4a188c710439384422d9a1c8c1b51a9901de1ef8076870f086462242d985b22d6a1c2cc4300022d7a1bfc3fb11e90df6326859486f739ac156437786d20f941314375891e14cc2b0436b86e218221b0c0051ce10d6e62685fd18950d2e2c183459c3618aa19fc00118b50cbe26482bb036b005c0da867516c506d60da8349065d06d60da83378006005c35541b5802e18c41108017066e18bc1978337002e06d4269814f00d607647278503093206dc0b38131040205d434980011bda32641ec8c9c836b0cbc19b8001002e326464d84cd04ca09ac60e8c9d091e0e2434782b305f606d219bc01716e60cbc5928b1303822ecc0ec8e4f01562ed20e0c30303810cbe2c7832e84cb09942c8432f802e2e4c0008c74861f0dc4187403f860600fa194c2ff007d0c66267805187ea0bfc6e98e8b00a100ae012802b01890c3e0c6872a85e3131464842ed86de082430142ad83660a2e0a6879e84db001c10641c186423b9a0dacdb90c5a09ec0a88dca83430c84479419381ea033a0b4c41b039a0c1a009c59f099a201c378851d0946004c250404f8bfa155a00fc2ff1145005e00b801f009e146464a404f802e007c2bc87d5009e070462a404f809e1aa40da401f803e001c02781690d52005c0d04169800e146400b816905da005c3ea81931ab235841d782c505921d0475084b0832715e4137404f803e013a0b4c001175d05760008baa809f1f0c00b815d18ca013c2e9415d802e05a400c804f02ba315464b82090a3232541068e04809f013c3ea8192843300045b041f180022ec20b4c01702d2001c0d0c00116e105a602781690b76064e2698519075e0b1412f819282d3005c00087d51761033e341869b019e11540ba409783121732036c3dd0975013e0b48017012e05a400b865702d21f5400b806d18aa325c64884cb0a32013c64a406d802e05a43ea81a1086a146400380170996357c00c82091bd626240368d5c812f025c62241a1800e35820b4c7d5002e05a46a78d451aa2132c00c82091cc606844b4893082d3005c3ea851902d22fdc6be8d771af6132c0e1c0150e0a03d40b8c685118105a600c8017038605c464b8c9102d2132c3378c9282e3005c1d783471d02398c0b4863705920d840b88392838736546cc8169099608246f58d9682e31a74342800102e2062c5d6415d98aa07846224097800e3502030cb2d16561cac593401f803e07c2027c6010031006e10483fb012d005e28c830f0036005c14581f1055a067c17880b28037013c00b80e502ba09b41d7853d1b6e0ffc2ed83630386006c030415d861e07c410c830f02ba31dc63e8c7b18c2398c18c8c2a82bb0864187815d1d750c6618a88f2861f1f54187801f875e0ca400f430f8432083423f8dd10432398c75d8315018a2f32030c08700c20c26070869901c50bc62a08db7088e1d5a156c541075e144419f83d71d010a2e0e183a6825f04bc2c941f1875e0d1c731801f05161fb422882ad09de01da00bc7d50f8605a400b41c5899a133c6aa415d899e1ae200bc15d002e0ebc1a38e630662118c22882f1061d057628c804f043208341d78e8106520b2400f847f0d7e07c4184815d03890c263878c4083e31c3c63d415d9be2376c0df858f1b7a31e200fc3af0516176c15681f102ba022a00bc017009e001c63783af1d0212c46f982c90d7e1c3c63040178612013c00b81bf0432007c62540178432083402780e50632313426880168633013c6f880031bb636f4595401f995a0ebc740818b1be60b245968c7b0e1e399c00f4219800e013a0e2ce7d18c105de0e281cd043206cc11e8176860f056c0d98197042202ca027c7c3009d0bc61d782ad013d0bae17f8e6e858f03cc07781b701ea13a2027c7d5009d0a9e0008bbe83c71334337404f8a32013a097c44f0a160cc2027c12f009e06d673183af068e06d4474826f08c60cc20c9ce63075e0d1c0aa83310c6e11440da809f074504be09782a703c6064a097c519054e013c62c812f18ba0c1c628849308ee317c2678c5b0b3e0b1a153c5190faa013c0008b7502d200045bc8b770b3e0a9c163ce63062a3a0416488f9100e37543c786f90de60f9425087b506d2136c2a642a7899e2dea0d8c4cf0bc60c0c271419398a214f40e1856104d904be3ea8519025e31740008b78825f0bac18382f1075e1c14342812f189e314461e819316360f6462d412f85e21c1434e8307009e00040b48b5916d60a9c5bb81b10b3e0ebc0c58dbd036e24c403c812f022a24542c08908854f070c1d78b6d0886)))) (q (q (ReplayFast.packedGroup 6 0x13e0028b2a8093011447a83f707e501160028b228057134c1d9802a807714f41c087750ed201943db4039801200ce0028b2e8037003c00a802900a60054007801b0053001458a401b802a003c0028b2303022ca200ac009001d004607983ef0da2022c23183d50ea5003e0078385001e0b64007801b002200a41c340118036003c0088015036a0d143a6869b07ea071400c82090b9205d40db80f3027e00cc0008c4904420d6a019cb1916ca0c8400b8b6316ca2d041fc820909fa0e4a014c4cf036a140c0db83ab0031006e008800f0d1900561c3800f802a02f400a801b005200cc008801918fe322c5908bcf04120c0c134821f190e1b2c1ba86411bda31c401c800f118100ce00a801b0022322c0148c1918fe133c00c820907f6025c34d86971ba2294417c85c9062a02fc2fd8c89027a013c642402f8122076c1f740298022005400d802f18fe322c00c8bcf0052321410484cf12d2140a014c20919020fd44c48c890066117c07a803b04e200a4643403b87ea133c0c583590d020342019cc81065231c2017cc1918fe322c267850c8057093c1c1401b80360054008803b005e000400c83fb017e027c269804502aa0ecc0c58ba28037004400a802b007600640248503036e0a84019801a809301243c8406984f636a2029c189008901261fa819a807700540e04039826e0c14012402f802a0044015c0011749005600a802b17960054015801118de319400b802f18c2133c0288c66805f0054015801118ca005c6338c6f03d200ac00a801118de319400b8c6706960124635402b807600ac0178015007100be015802f002a1d7400a800103d22e02017c02f0077005c00a865e805f004400a802f005500e60008b8106322c32017c02f000201245c3402f81a61752015c011002a00045c64015802200ac00a802f007201bc19781030626324460d8503019e011400c81b70cce10c40c3820900ae081201cc32f069231ca017c32f1922140c0ed8154802b00e4064806f099613ac081802f09120054086852f0b5a155416082dd00d20b0c029866d059203d40858187007608940e4401589960cbc64a80150e0a03d40b88bd0805f00bc14c81e300a22f52064c0c90071040e00b81b51919032603784cb065e31cc089850d183501be1978c968073005c1978c8d192e2c8c64784cb0cde14346f88c93183601bc01c8c7280df132c2478389003208241fc85ef131214bc64a4039898e01ba015c0110056040c01c80010191033e269814f0a0601ac0db8192819305141978017019e2eac5d3848909a6140c2a7801904be06dc1628397040900e60088103000200e40a2832f028e03245d7414783862c420a2c32f1761040e0158011020600041978bab09a6053c035849904fa051a081c10300020cbc5d4855d1621040e000832f172101de0008bc080df03f4168847f0e0a201c35f86850de210da015c349005500e626584cd176100ae0088001005600e4024c22103b100e61978baa80570cbc5d88ba903d606dc26880188023004405e8011007200ac63084d5009231a471d8c6d18ca005c2848c6680932c74632801718ce3a6c35d862d0a8e0062015c017005635941c88d73170601246c0806b01ea0a1c5fc4049802e1eec6b2402b89aa00ac71d801900022e045be8525171100ae00b865f003200ac2ac814f0a0612640b5831500920e5c000845917010126162807711d100e600882d9002e00e46338c650e8a30a201cc4d505ce0d2400b80491b0635fc6b98039029e05146c284c9058d00e600b83490071012626a82e7069201bc0a78145064e140c0358499009206dc08181670c7a17ec0c88001170a2e245c584c9049506466ba8d791af62e045fb859f026e00d43c4406f803200ae2ea8e93099a172a008c011070a005c1c8802b05b63112015c017072200643a28218802301bc00b84d5005606441a482e7035a0cbc60d8c93191a2c8c647837101fa11743c384f1002106b619781ad00022ce20d6c18909aa0b9c0008bad008a0abc3374191805601bc0c881ad065e306a0d6c4d5035a38ec19781e3802e324c639802f191906b600b832f164631cc64682e1191d0646037802b032206240d640cf802e033c5c84191832206b6000832f167106460008017032206d45d34191862601141998b910b3a2e52067cba7005e2eb2037ceaf0056064403784d5035a320460c8c7f05ce321c0678018835b13542f482e70742070400c80cf0f210646015806f09aa14f46df87750672064460c8b2118fe320c1328045190906460e085e90002062402286771741033e1fb819080df033c0158eaf0bd601bc1ab80190312115c1b7878c80df0d5c29e818909fe1b4a015c02b09aa01bc08982e7065e078c0db85bd0226062c0d6833d000203f464741e381e2145c0fa811c835b062c02282af047d01be1ab802b035a1e3400c83f703c601bc26a82071c760e82103c2070741078e0c5804503c60fdc0cd406f990e123c03741e3831601140f18c84805700ac757832f17a200045884285800231fa0cdc001013f16345d0402b835a00ac1ab809f0efe31ca04fc4d5013e3234591802f192638ec0cd8c8e813f0f3400084d5175a38ec5d4855d175615640a78045013e12640c383c5050a02a21e6c02f079700045d34357838231fa0cdc2d101fa066a015c32f0055) (q (ReplayFast.packedGroup 6 0x195421681bf03720f0422d839b0dd2020a010c021004b000c0038b2a8043008403f800b004a00f4020c371031a1324172843d0e260c0c14a88f90dca0f9c1f686550f1e06fc00186f901ce187c1e0805908b6181415b80410a46129201ec4c906060a543c781bf00060c545ce8eeb176d009603f80210926030c26482e300790086005805f000e000c008807f17060dc41058493013e039426482e5087a1c4c181870508fe36e417183e707da1954383878f0c8e18d46e8870300b61874010808f014201740c3818f154a1bfc09980f5004a139c1a1804303fe14840dd80e880bb15e430e805b0e0a191c24986e50aa601742d1857f0bda020c32c86610cba198c35286ed03be083c19d8025026604d4177862704ee09140ee891912360a9448b40a1860613243958187154a1bfc09980f50ef6009417a832506821b62047c08f062e1812010c49307760f041e180210aa2061c37f80bb024a1f2c21187c4811f05fc5c6405f80220b7a01ec3710416063426482e50e260a546f083e70caa1c1c0de805f0aa608bc01e80a080ff03ec03f801700163a1a03fc08f013e028c264818d002e37a46f881b7037e195400580d902aa168403f8d908147124c1ae80a281b3005c03f8c0a8147005c0058136811f005c008828c80f32f645fc82f317e50046008821d00f2067c3a74079802214fc26a806f043a04bc03c808f0146185c356859881471ee4008408f8a7e1354037821d0c16060c0ca80d904610216249860a80f3099c04d406f832e23aa02ac06f18690046008807900aa067c24885350eb21d3c10b821103661c542d880a3010101e6008819f0e9e0844042819f0e9e1d64248853504ea028c2fb846b0ed501462488aa50dfe0c240fe80ac802301e4008826d000e000c0fc80c9160a01445974011802201ea03cc185019a01e41a480c880f3027c2498079154a039438d8e9902c605ec3258003024d01e609c813b021e04440d98763013e124c0878111031600441a4808f00f1043e24980e5021e1bfc18481ef092605f2093c18905c62ce45d6863f1761043e001800b021e124c04f813b031206540c581390366061c0998127039e01d40a4864b100e0b8c3798bad076a2ec20c4c67f16ae00fc584410f821e2e6a03cc139027606cc10b849306be073c0c480788317239c045830b0565062645483cf056105f66fd817c82f7124c269817a829305241a686d50a2506160088003174e2c4c5dc80cf169905ee098817b1be9049e2428139024e06cc0e781848303027c005829282e3000c583416787f219fa09ec00316750446246819502220382087cb0f007e2e92047c38f0f420aca008c0110926182c0058011092608cc0c38541057e0da40068017013e040c0478d191b5633246048da11bf20fec1818652811f150415f8369002e043c00b8541057e0da4081808f02cd043e0168d1c811f201c32886f31bf2154c2f18c0c80e704f41d44011802e004474f40558272043c39d401182e22b1426a821d011e094c0cf81950022099c0d9813902620524039805482e3002c00b8ed7002e17640b8801705fe000c4518ba482e3005c33c416d995e1cac652416b87161b920b3ccc9198a0ef4208871282ab32d403f8d1a8297131c707836a828f0fd42a24145963a0014631413f8a52057c1a7410b8346042a06fc31d0642363204fc09f0006037c0038b05162e033c597413d88c611041114137800e045a08dc4f7179d027e005811b099204dc04f847f0d7e374409e82fd0a7a3a0a09ec0171dad046e09b80fb8016046a02bc0fb00ae1c2209bc07b03f204f40038003026d04f604f80cc826f092458b412f84b2177a04fc09f03c204bc373849302d904be04f81e10076124c0fc8003000e2c5c1d78b24823b124c2438ee91dd60edc20b82d7025d030629f80c08237005c2ec4119843e1c842e64117979e30b40678c8a82071324081409f813e043600b80c8813f027c0fc807b0156133c15d80c88217021c0334103898e368a018c7470061027e065809e81bf001c59140c9800e0a42060c19d019102ae00380c0813f001c01d80e5013e02aa064c7170305027e04f8048815702ac6468ca117a6033c61840ab8206083408580c901560a22064c4930192045c06f410b841a124c08540df81be324a085cc9705c630ea081c493033a1bfc0fa85ce81bf139433f40d19646001463f40cf8606228a064c31f18c903060018b2e809318e437e804902ce046a05ec0e101be061c09983b48157124c08b409f8712046437e864f035612dc060857080231354008409785322fba032c41b0295018620d830680a7032c19740498356166a01dc03b001e0a0201dc007001e07ca008c21d048d003e00781d113b203c428b83ef0da2004408e401587e63202008c1d11cd603cc28b825d06f605f40cc8010801f00541b0800e80731324178402b86fa165a00dc00500c1005600d800f002a001458e401b801e08a400d800f007216ec004803b00920014594802b00c90126002820916522c94591850303aa3c0a01dc009041201242658deb000a2cac37d80bf07ca26245964039801e00e400a801b001e014c01d8045000a14f458f8b0509920e72029c4d5009201140298ebd00d6140c0a781f5036e39b408e81670e4604c2037cc9b194e147c63b406581562caa029cebd0156) (ReplayFast.packedGroup 6 0xa647b8028805b1e6400780f9005a106c0188057032e152c0848ebf00da3a7202bc1d10132003a018c02d083614d40cf803100ae017404080ad0ade20d4212838c80af127c47882c4805b106c03c802c8063067c0848e9d06aa047c3a7402d80ae0192006c00f19020034645853f005a000c018837109aa1d9404280cc806314fc00785b3183100b629f800f033e0b52006c0371902003463880e500060db408d400d806e003c0068003092637c438380b501ea0424641802d0602038c644813300620bd2016c187033a00b41b88c18816b124c05e40b187921f241988463089223a2036c16500d9015e0e98ebe80a700dc48884a2809300dc7324041806e01046288c5505fa1e3c732831505920ae41618c52808301240208003182e036462b837101ce3152025c037100d012662a848f006e036462b82e3184d010602080490856014c0014049989e044c62a804b0006012419740538226072c62c8c5d006e036462b8db90b3e01046f88705100e19943168c551636385434286f10096313c02984a7059202c401d843b030e02d462f84ed184e080402b40b581b2177462b40b181b2315c05a80c105f6008462f405381ea03f401d819d0dfd012e2a180b118a20d242a180b118a23164073804b006e150c58d826b0076036462b811d1dd614dc18a847118bd012e01b80d918ae0dc460b836918b22c6c50e8c5d00a6167c01d87051be2201c249891f0096042c34e87070e661bc417d82c90612372c3c782f50942061c1a9810101fe3ac40b982271e11039e01b80d918ae38641fb8c2681bb10c402740b18162000a064c42f009d02c601b80d90f36315a027c03708fd001e01b80c9000e03640588033003602ec61d804f0006201c6dc870d0c5a2f1c18d80c5036230d418a82128193003c06c800b0163005c05d8116808b001406e4033808a02ec00d803318de033c5e54033803600cc1fd82090162013c20580028167006c05d8c6f06fe31aa058c00f01cd00ce05d80328037006c08680d88037006c354800e8037005c00d80c901b1006e130800f0162124c11981870a820afc1b480f10006005c00d803702d5006e01b800f0162124c1198541057e0da40c380f1003502c607480d9001e03c400180b101661cd40ce80fb065a00dc0028ef906e62c5207dc475016102ce07481d101b102c601b80e901b203c400185410176005c6388c8b190602c40db81d31912201c2c386f3072e02cc1b383e5081502c60788003001e005c39a8187033a2c8460c8373016209cc64440f1801e05a43ac40e9802e0a42073c00b01b103963df800e81bb005c5908b27163e1414591404f809e005c0a2404f802e013c1268c2c809f001c06c804f07663a74084815b024606a41bd404f806e02ec3ba8533002e12440278c8b041237c406683690ba2098a027c00501762cbc3ba8491041200dc2998b1f164e0cb406e83771df1000e595804f001e000c62d404f986e03942498c93009e0ebc64e40af84820f1c0eb80ae809f005c0278c8681cb2f5401b804f190e31e41758c92816700dc10080b30172061c0db8eb10b7e092a06ec037059637c435b8ef881b3005c02040bb802e01a405d800f0081033601b8b2118e2105464140bb86ba124c01b853d08fe1afc6e880bb000a2c7c37a8b228177374435f853d002e31c437a8c7e814700145968b2b164e095458f407d801e042464780f503ca0b3c59140758e3631ca012c07500fa3b2c0fb802481432a5c21381b3038e109c08280f080bf0014142403982a63a742394037806e000405180a100be02ec0668037000200e2066c4c3029e056c35484af08e6030c0d9813b026102ee01b800f0146000405040a3800600da02fc0370002083201bc03703f200dc02f84cf015501ae6068017182500de05184c3001e017c325814f041a1aa403584730a0612bc082813b026200dc234800902060cd4137405f80be02ec02f80cd020e01ac15740cd80be1aa4261815b01860334098813b055e11cc0d940cd829e0aba061c215043502ee00380a280bf017c00780a389922dc2050c4c918a9027e1698364811f0024593408380122c8a03fc4c509e501e60e9814304ba03ca02ec49300b901a6003805f83c200ea02ec0ad1549016e5b8800118a901660ab8c5280a300143d9404382ae01061288c52807f0cfc5bb401187ea059a003c007013e004414d4021899e080a008c0110042001c04f803f0992000c1758b348043004400384c9002e0084248809f00062cc41718b3a807f027c0b840118302001e0fc80030192001c1a484c9019a0bcc00b82eb1625001e00184c90022001c593401181920044072802100820cdc0108db90c5a001c5828303007e372c19583e516ae14c44d08b551c0a080423385e10eee2d42020c4910a5e3bac1db854f1c620c542ad85af11d201442b289a3056500460088160807b01a46454021813e008401e80410536000c59f85091669010604f80210536027c0108493007a13241718003166100f604f803d002e008409e403d80420602012c1fb01b900860fc8025007a0084005807f008601042648303100e0a543c78dc1037e0c547478d9b1dd6362a021c01100062e0c1798b7c807b0084005807f0022027c03c80430006132401e40438a0e3002010c02103f100f61b8818d1be20b9421e82950dca))) (q (q (ReplayFast.packedGroup 6 0x41c3cf81b2804b00740078019004a041c31381ed024203b2012c187001e0064354801f003606bc13c813b004a06dc0154025803600b4007801d004900b605b85c7089a0e8a015c01700da03240048144803f01840e6821701710076007801900560484029801d003d009e0368027022e30a4059805a803f0064007848d0926007c068802d0176011408b401f803e003c249801902b6053c0a681b3006204ac09080f105fa0064007815b091a124c021801b008e14a42488483005e0f9405a8369006600d41b184410f5500ce17e83e500ae1b2c6e086cf1bb602d41b4848308d6108420f8243030e00cc01ac009009100ce14f8737013e00cc16680408067057c01a83a70b9a0c8a017c2fd001e124c00d8019091a124424180cb00a200cc235808b005e0d941b484250546119c35d862d018209ec01e8d6d1a2e301c0348cc6805f11ac230802f0771014617e848306ce0124002804080930bf4024403389060e5c1ca83650012179c21f873c803b0064007802b0242014c0a680310256053c24684910926006c0ad80cb002e00741e480b1006611941a380b708060142029c1071166036a028c017090612041d281db00f900ce00b802d003100c62418019001e056c20d806f0365007633f84930922005c11c830d091a011c1e480b1014e119405b8403011a00c45888b39175a2e441b9801c8063005c000802c8057003c00c84930906120400d815b095e03bc07980d70262030c12d81b300de00ac00b802d006219fc000801716222e0459c8b9117620bb45d3403189061204007801902b612bc07980ef01ae04c412d81b300de00ac00b8491005a03d4249848d012200c2015c4830902003c00c815b095e03cc07780d70262096c0d9806f018608040db849300361234248802b00a2014c17e80330d3605d4000814480671afc0008625006600b2029c0051ac6363c6828d9319862ff4181818d023101460288b3516fa02f45cb405185fa01045a48b0f174a039c59b4041810a023a015c00f0926123402f8b1117362ea45c883050109006e007801900b2006c08380db024212ba00fc05f01062e6a00dc019001e0164296801f0082124c039813b01b6006c02880eb062200aa028c01b01220062015c00f00b2007c03580190a5a12042498051022a04ec06d827902b6053c09580eb0086112c015808900fd014600c800f00b214b4174813b01b6056c0318067046a0294098814f01d6010c36380510719006e02c800f00e604ec06d80f504f2010400c801b0a5a007c035807900e203ac0298017005a00045d581eb175101c600d8019001e0164296807304f2010409d807901b603d42498481003e01ac0ad80f302620a74031808900e223a4029407380e6003a035c4910c7204a4243405380be2eac5d48bad175e1474029401b8036003c2dc80188037006400780590a5a006c0ad801f00d601d413c813b048218e455280db005a03d401884dd044202440ed802f008604ac0448115089600ac03fc2970be6029412140318902003c065807900620f240588465068e100c03ec09500fa1d1403f80d90ee501fe5f5850909f501f603e8c13181e2fe45f381a1182101f606c823b019e367203cc4810032003c0ad814f09ea04c406186730f5211947294075801e016403580738032056c156403180961bc402786bf00e6000c00a80a3006231c2039cdd1001201e2035c283010e02a202cc019001e056c0d181a700b206ca02dc3230d2a1e9c3c08d0280b30a2c00c405180e60a5c1bc8751073e1d541f1401b8032003c354801b0082124c022c0090089010600c80af001d00e6007801909a600e200dc01b003f003c00c8483015d006e00b800f00321aa400d815b0082095c00f822b0dd6010e186804705d204fa00fc01700a2045c19080df180e345c00f8da88037006400780bf0d52134c0a784f5003604ec12081310906085406a824f06cd00d6186804300b20efc18180350f2901661558c0680a30174316801706a226541818be3127601aa021c30d12e20c0c17e8bfc8083124c2b0400f801e0062013cc8f17a2324463f807d00fe01d200cc051004e016c04b80190e8a0162013c0590082010c06580270c61010604b849300b6010400083af1685025e3188043802e010a034c20901cd00ce6418033186500fe09c80f8807701a4055401b8142003a006c01b0019009e30c803b01ba0104099805b004e000458580e51665009e02d87cd012e02b415e80010d9600fc58581ab004d037601d8041000203741b7836d007e18e459940fb82b61ce207cc13b0e7103c6004877c819335ac5fa8d631ad21704078407980022c3c5d08179171d012603c8049087e0eb2049cd6f1ae203246b5408d811a05043f980930fe903961b780e481e30bfc0244037806e0c3a074c03702d9039e01b839881cb00dc28a40d9806e0baa066c037051d032601b872a818300dc75340bd806e0a5205ac0371b8902b601b832a810b00dc7724081806e0b9203cc037113501b601b8de880cb00dc6f8405d806e36e202bc03705ed00b60078491000600b402b80c9006e003c2498e9518e5015e01b800f0922000c246849308fe1afc018847518e100c61b686e1065a0332016c037001e12342498b2518ea32640ac83b0801b09cc016800d001e16e43df800307e600dc6f88e150d92) (ReplayFast.packedGroup 4 0x9c0048c9f183a319c64c8ca10b3e063405e85e3019a079a004c0651c2a00340048371028e03a40c68c6e80130174316804f184603dc13f834500420bf46384007800a00ac00780190d52007400d816f0012001c00a80250006004c013cc95191e319460d80371919004e00180651c2a009c0148c9f164a004c64c4029800608b460a8c39186600dc614402797a62f143ad8bc6804b1aa400f83210002017431680c5161e2c4c3a28b08803f00045d38b8116722ea45d68037175d005600b815d002e00543518025003e331c3a28cb8803f16ac00f82a6804b0ebc67f401f806e2b2200bc003193632a46358ca3006e308200ac04b00ca370470a80150002015200acbb3172a293459e400989aa0064007815b02ee026a003c01d02de001400d86cd056a01940048e15000600a400a4005801e0064354802b003e04cc00b80050012001c5914017802e0094000800700bd00965cd8b9f161e1dec5d0401f804a003c00c86a9003e00ac00e8aa5030e00b424284d5025a03cc15f81b706d202fc00b802700da0024049402d8036009400e800f0c4e2a940c58019003e0bbc38d813101d60fba015c01d0032003c0ad84d3029e140c01580e307d604c2015c019029e12bc007815b027600e40d94025801e006400e815b004a038c070813b0242)) (q (ReplayFast.packedGroup 3 0xc003802b001207c403b80010ece2d5a004c0030012008c0088009000600ac2c685aa8013000c002800f00321aa400e801b0022002407180e1027600fc0828013003e02040064013839a0262004c003000e004c11b80088027061c026800d803600ac06985b680130044002809d0032003c0ad86a9005614a400d8081199e33342f1851d1365000e0038019001e056c354802b0a52001400e801b001a000c00480fb007e038c0c3823d013a004c00a8c651836052c64b4015802a30ec21c8c22802b103400a8371184100561fa85e3081a26cc1b8851d183d004e04e8c9b194211bc0a885e313650026001800d002e) (ReplayFast.packedGroup 2 0x6001400080651c2a001a002c00500f60002003c1f90c5600ea001c003018e0002002c10d0001000e0058001801e006400081a502b6000c09d82ac80070064007815b0002069400e80e303520ab2000c005000e000c00086a705520f2c002802b07f61a5419086a28003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25058 : (runProg 6 (evenMask 217) (s25058,get4 s25058 0) p25058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h68 h69 h75 h85 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25058 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5122,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1466,(R Z6062 u70 70),Z1466,Z1466⟩,⟨(R Z2342 u101 101),(R Z6994 u70 70),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3228⟩,⟨⟨(R Z588 u11 11),Z5289,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1647 96),Z6376,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2507 113),(R Z7138 u71 71),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3493⟩,⟨⟨Z1009,Z5618,Z1009,Z1009⟩,⟨(R u54 Z1932 54),Z6708,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2816,(R Z7441 u77 77),Z2816,Z2816⟩,Z3771⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5809,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2171,(R (R Z6831 u68 68) u101 101),Z2171,Z2171⟩,⟨Z3018,Z7714,Z3018,Z3018⟩,Z4779⟩⟩,⟨⟨⟨Z263,Z5160,Z263,Z263⟩,⟨(R u32 Z1520 32),(R Z6120 u71 71),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2378 112),(R Z7049 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z695,Z5368,Z695,Z695⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6500,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7157 u71 71),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3566⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5679,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨Z1993,(R (R Z6739 u68 68) u71 71),Z1993,Z1993⟩,⟨(R u54 Z2844 54),(R (R Z7467 u77 77) u101 101),(R u54 Z2844 54),(R u54 Z2844 54)⟩,Z3830⟩,⟨⟨Z1343,Z5836,Z1343,Z1343⟩,⟨(R u75 Z2219 75),(R Z6852 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3055,(R Z7773 u101 101),Z3055,Z3055⟩,Z4900⟩⟩,⟨⟨⟨Z377,Z5222,Z377,Z377⟩,⟨(R u96 Z1561 96),(R Z6168 u71 71),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2428 112),(R Z7085 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3372⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5430,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,(R Z6572 u101 101),Z1796,Z1796⟩,⟨(R Z2679 u115 115),Z7239,(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3641⟩,⟨⟨Z1167,Z5720,Z1167,Z1167⟩,⟨(R u48 Z2048 48),(R (R Z6779 u68 68) u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2939 113),(R Z7493 u101 101),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3863⟩,⟨⟨Z1378,Z5871,Z1378,Z1378⟩,⟨(R u48 Z2248 48),(R Z6880 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3115,Z5007⟩⟩,⟨⟨⟨Z501,Z5253,Z501,Z501⟩,⟨(R u96 Z1602 96),(R Z6316 u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2472 112),(R Z7118 u71 71),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3437⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5531,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1856,(R Z6626 u101 101),Z1856,Z1856⟩,⟨(R u54 Z2754 54),(R Z7409 u77 77),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3703⟩,⟨⟨(R u32 Z1221 32),Z5758,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6798 u68 68) u101 101),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2986,(R Z7611 u101 101),Z2986,Z2986⟩,Z3883⟩,⟨⟨(R u32 Z1420 32),(R Z5992 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2287 112),(R (R Z6936 u70 70) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3158,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5138,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1485,(R Z6076 u70 70),Z1485,Z1485⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z7006 u70 70),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3235⟩,⟨⟨(R u75 Z595 75),Z5303,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1651 96),Z6400,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2550 113),(R Z7143 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3510⟩,⟨⟨Z1019,Z5640,Z1019,Z1019⟩,⟨(R (R Z1971 u101 101) u118 118),(R (R (R Z6716 u68 68) u70 70) u77 77),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2823,(R Z7447 u77 77),Z2823,Z2823⟩,Z3794⟩,⟨⟨Z1315,Z5813,Z1315,Z1315⟩,⟨Z2182,(R Z6836 u68 68),Z2182,Z2182⟩,⟨(R (R Z3025 u51 51) u57 57),Z7729,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4810⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5173,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1531 32),(R Z6132 u71 71),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2388 112),(R (R Z7071 u71 71) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5388,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1752,Z6520,Z1752,Z1752⟩,⟨Z2667,(R Z7168 u71 71),Z2667,Z2667⟩,Z3613⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5690,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨Z2020,(R (R Z6744 u68 68) u71 71),Z2020,Z2020⟩,⟨(R Z2888 u118 118),(R Z7472 u77 77),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3847⟩,⟨⟨Z1351,Z5855,Z1351,Z1351⟩,⟨Z2227,(R (R Z6857 u68 68) u101 101),Z2227,Z2227⟩,⟨Z3077,Z7793,Z3077,Z3077⟩,Z4908⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u71 71),Z5231,(R (R (R Z401 u68 68) u70 70) u71 71),(R (R (R Z401 u68 68) u70 70) u71 71)⟩,⟨(R u32 Z1574 32),Z6212,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2432 112),(R Z7091 u71 71),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3394⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5473,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z6592,Z1818,Z1818⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7262,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3660⟩,⟨⟨(R u85 Z1178 85),Z5727,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2064 112),(R (R Z6784 u68 68) u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,Z7532,Z2962,Z2962⟩,Z3869⟩,⟨⟨Z1395,(R Z5895 u77 77),Z1395,Z1395⟩,⟨(R u48 Z2259 48),(R (R Z6888 u70 70) u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3131 u57 57),Z5028⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5260,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1606 96),(R Z6324 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2476 112),(R Z7122 u71 71),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3449⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5551,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1867 u68 68),Z6644,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7414 u77 77),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3716⟩,⟨⟨(R u96 Z1242 96),Z5784,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,(R Z6805 u68 68),Z2136,Z2136⟩,⟨Z2990,(R Z7697 u101 101),Z2990,Z2990⟩,Z4742⟩,⟨⟨(R u32 Z1431 32),(R Z6002 u68 68),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2303,(R (R Z6940 u70 70) u77 77),Z2303,Z2303⟩,(R u54 Z3167 54),Z5070⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z5142,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨(R u85 Z1497 85),(R Z6092 u70 70),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2351 48),(R Z7020 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3259⟩,⟨⟨Z628,Z5307,Z628,Z628⟩,⟨(R u96 Z1655 96),Z6424,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2557 113),(R (R Z7148 u71 71) u101 101),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3536⟩,⟨⟨Z1030,Z5646,Z1030,Z1030⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z6723 u68 68) u70 70) u101 101),(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,⟨(R Z2834 u115 115),(R Z7452 u77 77),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3816⟩,⟨⟨Z1327,Z5819,Z1327,Z1327⟩,⟨Z2186,(R (R Z6840 u68 68) u101 101),Z2186,Z2186⟩,⟨Z3044,Z7739,Z3044,Z3044⟩,Z4850⟩⟩,⟨⟨⟨Z310,Z5185,Z310,Z310⟩,⟨(R u96 Z1546 96),(R Z6142 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),(R (R Z7075 u71 71) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3324⟩,⟨⟨Z740,Z5409,Z740,Z740⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6538 u101 101),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2671,(R Z7189 u77 77),Z2671,Z2671⟩,Z3617⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5701,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R Z2027 u71 71) u101 101),(R (R Z6749 u68 68) u77 77),(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨(R u113 Z2924 113),(R Z7477 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3854⟩,⟨⟨Z1357,Z5863,Z1357,Z1357⟩,⟨(R u75 Z2231 75),(R (R Z6862 u68 68) u101 101),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3093,Z4926⟩⟩,⟨⟨⟨Z471,Z5238,Z471,Z471⟩,⟨(R u32 Z1578 32),Z6228,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2436 112),(R Z7097 u71 71),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3412⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5480,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1834,(R Z6602 u101 101),Z1834,Z1834⟩,⟨(R u113 Z2718 113),(R Z7398 u77 77),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3668⟩,⟨⟨(R u85 Z1189 85),Z5742,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2083,(R (R Z6789 u68 68) u77 77),Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7545 u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3875⟩,⟨⟨(R u75 Z1400 75),(R (R Z5956 u68 68) u70 70),(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u112 Z2273 112),(R (R (R Z6893 u70 70) u71 71) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3146,Z5058⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5264,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1629 32),(R Z6338 u77 77),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2480 112),(R Z7128 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3455⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5558,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1873,Z6668,Z1873,Z1873⟩,⟨Z2796,(R Z7420 u77 77),Z2796,Z2796⟩,Z3760⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5792,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R (R Z6810 u68 68) u101 101),Z2146,Z2146⟩,⟨Z2995,Z7703,Z2995,Z2995⟩,Z4759⟩,⟨⟨(R u96 Z1445 96),(R Z6020 u68 68),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2310,(R (R Z6963 u70 70) u101 101),Z2310,Z2310⟩,Z3191,Z5083⟩⟩⟩,⟨⟨⟨⟨Z160,Z5146,Z160,Z160⟩,⟨Z1505,(R (R Z6110 u71 71) u77 77),Z1505,Z1505⟩,⟨(R u48 Z2364 48),(R Z7044 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3264⟩,⟨⟨Z671,Z5312,Z671,Z671⟩,⟨Z1712,Z6444,Z1712,Z1712⟩,⟨Z2645,(R Z7152 u71 71),Z2645,Z2645⟩,Z3559⟩,⟨⟨(R Z1039 u68 68),Z5654,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1988,(R (R Z6734 u68 68) u71 71),Z1988,Z1988⟩,⟨(R Z2839 u115 115),(R Z7458 u77 77),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3821⟩,⟨⟨Z1339,Z5828,Z1339,Z1339⟩,⟨Z2203,(R Z6847 u68 68),Z2203,Z2203⟩,⟨(R Z3050 u115 115),(R Z7747 u101 101),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4871⟩⟩,⟨⟨⟨Z357,Z5197,Z357,Z357⟩,⟨(R u96 Z1556 96),(R Z6160 u71 71),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),(R (R Z7080 u71 71) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3333⟩,⟨⟨Z777,Z5415,Z777,Z777⟩,⟨(R u3 Z1772 3),Z6556,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R Z2675 u115 115),(R Z7198 u77 77),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3632⟩,⟨⟨(R u85 Z1122 85),Z5705,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2035 48),(R (R Z6756 u68 68) u101 101),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),(R Z7485 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3859⟩,⟨⟨Z1362,Z5867,Z1362,Z1362⟩,⟨Z2236,(R Z6868 u68 68),Z2236,Z2236⟩,Z3104,Z4934⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5243,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),(R Z6300 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2461 48),(R Z7101 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3432⟩,⟨⟨Z927,Z5500,Z927,Z927⟩,⟨Z1846,(R Z6616 u101 101),Z1846,Z1846⟩,⟨(R u54 Z2738 54),(R Z7404 u77 77),(R u54 Z2738 54),(R u54 Z2738 54)⟩,Z3684⟩,⟨⟨(R u32 Z1212 32),Z5746,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6793 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2982,(R Z7589 u101 101),Z2982,Z2982⟩,Z3879⟩,⟨⟨Z1404,(R Z5964 u68 68),Z1404,Z1404⟩,⟨(R u112 Z2280 112),(R Z6906 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3154,Z5062⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5272,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1643 96),(R Z6346 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R Z7134 u71 71),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3465⟩,⟨⟨Z993,Z5586,Z993,Z993⟩,⟨(R (R Z1897 u5 5) u33 33),Z6696,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R Z2809 u51 51),(R Z7435 u77 77),(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3764⟩,⟨⟨Z1284,Z5801,Z1284,Z1284⟩,⟨Z2166,(R Z6816 u68 68),Z2166,Z2166⟩,⟨Z2999,(R Z7709 u101 101),Z2999,Z2999⟩,Z4770⟩,⟨⟨(R u96 Z1452 96),(R (R Z6042 u70 70) u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2314,(R Z6985 u70 70),Z2314,Z2314⟩,(R Z3210 u118 118),Z5104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5127,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1476,(R Z6064 u70 70),Z1476,Z1476⟩,⟨(R (R Z2343 u77 77) u101 101),(R Z7000 u70 70),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3229⟩,⟨⟨(R Z590 u11 11),Z5290,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1648 96),Z6380,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2508 113),(R Z7139 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨Z1015,Z5622,Z1015,Z1015⟩,⟨(R u54 Z1934 54),Z6710,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2817,(R Z7443 u77 77),Z2817,Z2817⟩,Z3773⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5810,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2172,(R Z6832 u68 68),Z2172,Z2172⟩,⟨(R (R Z3020 u51 51) u57 57),Z7715,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4780⟩⟩,⟨⟨⟨Z267,Z5163,Z267,Z267⟩,⟨(R u32 Z1521 32),(R Z6126 u71 71),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2385 112),(R Z7052 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z697,Z5381,Z697,Z697⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6504 u101 101),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7159 u71 71),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3572⟩,⟨⟨(R u85 Z1072 85),Z5681,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1996,(R (R (R Z6740 u68 68) u71 71) u101 101),Z1996,Z1996⟩,⟨(R u54 Z2852 54),(R Z7468 u77 77),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z3831⟩,⟨⟨Z1347,Z5848,Z1347,Z1347⟩,⟨Z2223,(R Z6853 u68 68),Z2223,Z2223⟩,⟨Z3056,(R Z7775 u101 101),Z3056,Z3056⟩,Z4903⟩⟩,⟨⟨⟨Z378,Z5224,Z378,Z378⟩,⟨Z1570,(R Z6174 u77 77),Z1570,Z1570⟩,⟨(R u112 Z2429 112),(R Z7086 u71 71),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3375⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5453,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6576,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2681,Z7248,Z2681,Z2681⟩,Z3649⟩,⟨⟨(R Z1172 u21 21),Z5722,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2050 48),(R (R Z6780 u68 68) u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z7513,Z2946,Z2946⟩,Z3864⟩,⟨⟨(R Z1383 u11 11),Z5872,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2249 48),(R Z6882 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3121,Z5024⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5256,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1603 96),(R (R Z6318 u77 77) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2473 112),(R Z7119 u71 71),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3439⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5537,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1858,(R Z6628 u101 101),Z1858,Z1858⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z7410 u77 77),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3704⟩,⟨⟨(R u96 Z1232 96),Z5760,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6799 u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2987,Z7688,Z2987,Z2987⟩,Z3884⟩,⟨⟨(R u32 Z1425 32),(R Z5994 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2292,(R (R Z6937 u70 70) u77 77),Z2292,Z2292⟩,(R u54 Z3163 54),Z5067⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5139,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1488 u21 21),(R Z6080 u70 70),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z7007 u70 70),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3236⟩,⟨⟨(R Z617 u68 68),Z5304,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1652 96),Z6412,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2551 113),(R Z7144 u71 71),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3512⟩,⟨⟨Z1022,Z5643,Z1022,Z1022⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z6718 u68 68) u70 70),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2827,(R Z7449 u77 77),Z2827,Z2827⟩,Z3799⟩,⟨⟨Z1316,Z5814,Z1316,Z1316⟩,⟨Z2183,(R Z6837 u68 68),Z2183,Z2183⟩,⟨Z3031,Z7734,Z3031,Z3031⟩,Z4829⟩⟩,⟨⟨⟨(R u3 Z307 3),Z5178,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u32 Z1532 32),(R Z6134 u71 71),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),(R (R Z7072 u71 71) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3318⟩,⟨⟨(R Z723 u70 70),Z5389,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1759 u97 97),Z6524,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2668,(R Z7169 u71 71),Z2668,Z2668⟩,Z3614⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5692,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R Z2024 u101 101),(R (R Z6745 u68 68) u71 71),(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R Z2890 u118 118),(R Z7473 u77 77),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3848⟩,⟨⟨Z1353,Z5856,Z1353,Z1353⟩,⟨(R u75 Z2228 75),(R (R Z6859 u68 68) u101 101),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3078,Z7795,Z3078,Z3078⟩,Z4910⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5232,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1575 32),Z6218,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2433 112),(R Z7093 u71 71),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3395⟩,⟨⟨Z883,Z5476,Z883,Z883⟩,⟨Z1821,Z6596,Z1821,Z1821⟩,⟨(R u49 Z2692 49),Z7264,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3661⟩,⟨⟨Z1181,Z5733,Z1181,Z1181⟩,⟨(R u112 Z2067 112),(R (R (R Z6785 u68 68) u77 77) u101 101),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,Z7536,Z2965,Z2965⟩,Z3870⟩,⟨⟨(R u75 Z1396 75),Z5930,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u48 Z2260 48),(R (R Z6890 u70 70) u71 71),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3132,Z5039⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5261,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1607 96),(R Z6326 u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2477 112),(R Z7124 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3451⟩,⟨⟨Z967,Z5554,Z967,Z967⟩,⟨(R Z1868 u68 68),Z6648,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2787,(R Z7416 u77 77),Z2787,Z2787⟩,Z3756⟩,⟨⟨(R u96 Z1245 96),Z5785,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2139,(R Z6807 u68 68),Z2139,Z2139⟩,⟨Z2991,Z7699,Z2991,Z2991⟩,Z4751⟩,⟨⟨(R u32 Z1432 32),(R Z6004 u68 68),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2305,(R (R Z6943 u70 70) u77 77),Z2305,Z2305⟩,(R u54 Z3175 54),Z5071⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z5143,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1499,(R Z6096 u70 70),Z1499,Z1499⟩,⟨(R u48 Z2352 48),(R Z7021 u70 70),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3260⟩,⟨⟨Z634,Z5308,Z634,Z634⟩,⟨(R u96 Z1656 96),Z6428,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2558 113),(R (R Z7149 u71 71) u101 101),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3553⟩,⟨⟨(R Z1036 u68 68),Z5649,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R Z1976 u70 70) u118 118),(R (R Z6724 u68 68) u70 70),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨(R Z2835 u115 115),(R Z7454 u77 77),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3817⟩,⟨⟨Z1333,Z5824,Z1333,Z1333⟩,⟨Z2187,(R Z6841 u68 68),Z2187,Z2187⟩,⟨(R Z3046 u115 115),Z7740,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4854⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5186,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1547 96),(R Z6148 u71 71),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),(R (R Z7076 u71 71) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3326⟩,⟨⟨Z748,Z5412,Z748,Z748⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6540 u101 101),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2672,(R Z7192 u77 77),Z2672,Z2672⟩,Z3618⟩,⟨⟨Z1095,Z5702,Z1095,Z1095⟩,⟨(R Z2028 u71 71),(R Z6751 u68 68),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R u113 Z2927 113),(R Z7478 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3855⟩,⟨⟨Z1358,Z5864,Z1358,Z1358⟩,⟨Z2232,(R Z6865 u68 68),Z2232,Z2232⟩,Z3099,Z4929⟩⟩,⟨⟨⟨Z472,Z5239,Z472,Z472⟩,⟨(R u32 Z1579 32),(R Z6294 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2437 112),(R Z7098 u71 71),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3415⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5484,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1839,(R Z6604 u101 101),Z1839,Z1839⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7401 u77 77),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3670⟩,⟨⟨Z1192,Z5743,Z1192,Z1192⟩,⟨Z2084,(R (R Z6790 u68 68) u77 77),Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),Z7551,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3876⟩,⟨⟨Z1401,(R (R Z5958 u68 68) u71 71),Z1401,Z1401⟩,⟨(R u112 Z2274 112),(R (R Z6894 u70 70) u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3147,Z5059⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5265,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1631 32),(R Z6340 u77 77),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2481 112),(R (R Z7129 u71 71) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3456⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5560,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1892 u33 33),Z6670,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2797,(R Z7421 u77 77),Z2797,Z2797⟩,Z3761⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5793,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2156,(R Z6811 u68 68),Z2156,Z2156⟩,⟨Z2996,(R Z7705 u101 101),Z2996,Z2996⟩,Z4761⟩,⟨⟨(R u96 Z1446 96),(R Z6024 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2311,(R Z6982 u70 70),Z2311,Z2311⟩,Z3194,Z5091⟩⟩⟩,⟨⟨⟨⟨Z161,Z5147,Z161,Z161⟩,⟨(R u85 Z1507 85),(R Z6116 u71 71),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2375 112),(R (R Z7045 u71 71) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z676,Z5358,Z676,Z676⟩,⟨Z1723,Z6446,Z1723,Z1723⟩,⟨Z2646,(R Z7154 u71 71),Z2646,Z2646⟩,Z3560⟩,⟨⟨(R Z1040 u68 68),Z5656,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1989,(R (R Z6735 u68 68) u71 71),Z1989,Z1989⟩,⟨Z2840,(R Z7459 u77 77),Z2840,Z2840⟩,Z3822⟩,⟨⟨Z1340,Z5832,Z1340,Z1340⟩,⟨(R Z2214 u11 11),(R (R Z6848 u68 68) u101 101),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3051 u115 115),Z7752,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4873⟩⟩,⟨⟨⟨Z359,Z5203,Z359,Z359⟩,⟨(R u96 Z1557 96),(R Z6162 u71 71),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),(R (R Z7081 u71 71) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5423,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u3 Z1774 3),Z6560,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R Z2676 u115 115),(R Z7199 u77 77),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3635⟩,⟨⟨(R u85 Z1126 85),Z5706,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2039 48),(R Z6757 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2934 113),(R Z7486 u77 77),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3860⟩,⟨⟨Z1369,Z5868,Z1369,Z1369⟩,⟨Z2242,(R Z6870 u68 68),Z2242,Z2242⟩,Z3105,Z4935⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5244,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),(R Z6306 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2466 48),(R Z7104 u71 71),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3433⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5501,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1847,(R Z6618 u101 101),Z1847,Z1847⟩,⟨(R u54 Z2748 54),(R Z7405 u77 77),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3688⟩,⟨⟨(R u32 Z1215 32),Z5749,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6795 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2983,(R Z7608 u101 101),Z2983,Z2983⟩,Z3880⟩,⟨⟨(R u75 Z1406 75),(R (R Z5970 u68 68) u77 77),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2281 112),(R (R Z6932 u70 70) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3155,Z5063⟩⟩,⟨⟨⟨(R u75 (R Z563 u67 67) 75),Z5280,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1644 96),Z6362,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R Z7135 u71 71),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3488⟩,⟨⟨Z999,Z5597,Z999,Z999⟩,⟨Z1924,Z6698,Z1924,Z1924⟩,⟨(R Z2810 u51 51),(R Z7437 u77 77),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3765⟩,⟨⟨Z1287,Z5803,Z1287,Z1287⟩,⟨Z2167,(R Z6817 u68 68),Z2167,Z2167⟩,⟨Z3005,(R Z7710 u101 101),Z3005,Z3005⟩,Z4771⟩,⟨⟨(R u96 Z1456 96),(R (R Z6044 u70 70) u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,(R Z6991 u70 70),Z2315,Z2315⟩,Z3211,Z5110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5133,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1479,(R (R Z6072 u70 70) u101 101),Z1479,Z1479⟩,⟨(R Z2344 u77 77),(R Z7003 u70 70),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3233⟩,⟨⟨Z591,Z5293,Z591,Z591⟩,⟨(R u96 Z1649 96),Z6388,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2515 113),(R Z7141 u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩,⟨⟨Z1016,Z5624,Z1016,Z1016⟩,⟨(R u54 Z1943 54),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2821,(R Z7444 u77 77),Z2821,Z2821⟩,Z3774⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5811,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2177,(R Z6833 u68 68),Z2177,Z2177⟩,⟨(R (R Z3021 u51 51) u57 57),Z7716,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4781⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5164,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1522 32),(R Z6128 u71 71),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),(R (R Z7068 u71 71) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z716,Z5386,Z716,Z716⟩,⟨Z1749,Z6508,Z1749,Z1749⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7162 u71 71),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3589⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5684,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨Z2002,(R (R Z6741 u68 68) u71 71),Z2002,Z2002⟩,⟨(R u54 Z2853 54),(R Z7470 u77 77),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z3832⟩,⟨⟨Z1348,Z5849,Z1348,Z1348⟩,⟨(R u75 Z2224 75),(R Z6855 u68 68),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3066,Z7776,Z3066,Z3066⟩,Z4904⟩⟩,⟨⟨⟨Z379,Z5227,Z379,Z379⟩,⟨Z1572,Z6194,Z1572,Z1572⟩,⟨(R u112 Z2430 112),(R (R Z7087 u71 71) u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3378⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5455,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6580,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u54 (R u49 Z2682 49) 54),(R Z7257 u101 101),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3654⟩,⟨⟨Z1173,Z5723,Z1173,Z1173⟩,⟨(R u112 Z2058 112),(R (R Z6782 u68 68) u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R Z7514 u101 101),Z2958,Z2958⟩,Z3866⟩,⟨⟨Z1388,(R Z5883 u71 71),Z1388,Z1388⟩,⟨(R u48 Z2254 48),(R (R Z6884 u70 70) u71 71),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3126 u57 57),Z5026⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5258,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1604 96),(R (R Z6320 u77 77) u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2474 112),(R (R Z7120 u71 71) u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3445⟩,⟨⟨Z936,Z5540,Z936,Z936⟩,⟨Z1865,Z6632,Z1865,Z1865⟩,⟨(R u54 (R Z2756 u50 50) 54),(R Z7412 u77 77),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3706⟩,⟨⟨(R u96 Z1236 96),Z5766,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6802 u68 68),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2988,Z7690,Z2988,Z2988⟩,Z3885⟩,⟨⟨(R u32 Z1426 32),(R Z5996 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2295,(R (R (R Z6938 u70 70) u77 77) u101 101),Z2295,Z2295⟩,Z3165,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5140,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R Z1490 u21 21),(R Z6088 u70 70),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2349 48),(R Z7008 u70 70),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3248⟩,⟨⟨Z621,Z5305,Z621,Z621⟩,⟨(R u96 Z1653 96),Z6416,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2552 113),(R (R Z7145 u71 71) u101 101),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3514⟩,⟨⟨Z1024,Z5644,Z1024,Z1024⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R Z6720 u68 68) u70 70),(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,⟨Z2828,(R Z7450 u77 77),Z2828,Z2828⟩,Z3810⟩,⟨⟨Z1317,Z5815,Z1317,Z1317⟩,⟨Z2184,(R Z6838 u68 68),Z2184,Z2184⟩,⟨Z3032,Z7737,Z3032,Z3032⟩,Z4831⟩⟩,⟨⟨⟨Z308,Z5183,Z308,Z308⟩,⟨(R u32 Z1534 32),(R Z6136 u71 71),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2402 48),(R (R Z7073 u71 71) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3320⟩,⟨⟨Z738,Z5399,Z738,Z738⟩,⟨(R (R Z1760 u66 66) u97 97),Z6528,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2669,(R Z7170 u71 71),Z2669,Z2669⟩,Z3615⟩,⟨⟨(R u85 (R u69 Z1084 69) 85),Z5696,(R u85 (R u69 Z1084 69) 85),(R u85 (R u69 Z1084 69) 85)⟩,⟨(R (R Z2025 u71 71) u101 101),(R (R Z6746 u68 68) u71 71),(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R Z2892 u118 118),(R Z7475 u77 77),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3850⟩,⟨⟨Z1355,Z5859,Z1355,Z1355⟩,⟨Z2229,(R (R Z6860 u68 68) u101 101),Z2229,Z2229⟩,⟨Z3080,(R Z7814 u101 101),Z3080,Z3080⟩,Z4916⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5233,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1576 32),Z6220,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2434 112),(R Z7094 u71 71),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3397⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5478,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,Z6598,Z1822,Z1822⟩,⟨(R u49 Z2693 49),(R Z7266 u101 101),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3665⟩,⟨⟨(R u85 Z1185 85),Z5738,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2073 112),(R (R Z6786 u68 68) u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7539 u101 101),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3871⟩,⟨⟨Z1397,Z5942,Z1397,Z1397⟩,⟨(R u48 Z2261 48),(R (R Z6891 u70 70) u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3133,Z5053⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5262,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1608 96),(R Z6334 u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2478 112),(R Z7125 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3452⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5555,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1869 u68 68),Z6660,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2789,(R Z7417 u77 77),Z2789,Z2789⟩,Z3758⟩,⟨⟨Z1254,Z5786,Z1254,Z1254⟩,⟨Z2144,(R Z6808 u68 68),Z2144,Z2144⟩,⟨Z2993,Z7701,Z2993,Z2993⟩,Z4755⟩,⟨⟨(R u96 Z1440 96),(R Z6008 u68 68),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2306,(R (R Z6944 u70 70) u77 77),Z2306,Z2306⟩,(R u54 Z3176 54),Z5072⟩⟩⟩,⟨⟨⟨⟨Z158,Z5144,Z158,Z158⟩,⟨(R u85 Z1501 85),(R Z6100 u70 70),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2360 48),(R (R Z7038 u71 71) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3261⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5309,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1657 96),Z6436,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2574 u118 118),(R (R Z7150 u71 71) u101 101),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3555⟩,⟨⟨Z1037,Z5651,Z1037,Z1037⟩,⟨Z1977,(R (R Z6731 u68 68) u71 71),Z1977,Z1977⟩,⟨(R Z2836 u115 115),(R Z7455 u77 77),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3818⟩,⟨⟨Z1335,Z5825,Z1335,Z1335⟩,⟨Z2188,(R Z6844 u68 68),Z2188,Z2188⟩,⟨(R Z3047 u115 115),(R Z7744 u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4868⟩⟩,⟨⟨⟨Z354,Z5189,Z354,Z354⟩,⟨(R u96 Z1548 96),(R Z6156 u71 71),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2406 48),(R (R Z7078 u71 71) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3328⟩,⟨⟨(R Z749 u11 11),Z5413,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1765,Z6544,Z1765,Z1765⟩,⟨Z2673,(R Z7193 u77 77),Z2673,Z2673⟩,Z3619⟩,⟨⟨(R u54 Z1111 54),Z5703,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z6754 u68 68),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R u113 Z2928 113),(R Z7483 u77 77),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3856⟩,⟨⟨Z1359,Z5865,Z1359,Z1359⟩,⟨(R u75 Z2234 75),(R Z6866 u68 68),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3101,Z4932⟩⟩,⟨⟨⟨Z475,Z5240,Z475,Z475⟩,⟨(R u32 Z1580 32),(R Z6297 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2457 48),(R (R Z7099 u71 71) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3417⟩,⟨⟨Z920,Z5487,Z920,Z920⟩,⟨Z1844,(R Z6606 u101 101),Z1844,Z1844⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7402 u77 77),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3672⟩,⟨⟨(R Z1199 u71 71),Z5744,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6791 u68 68) u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2978,Z7563,Z2978,Z2978⟩,Z3877⟩,⟨⟨(R u75 Z1402 75),(R (R Z5960 u68 68) u71 71),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u112 Z2275 112),(R (R Z6898 u70 70) u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3152,Z5060⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5266,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1636 32),(R Z6342 u77 77),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2482 112),(R Z7130 u71 71),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3460⟩,⟨⟨Z989,Z5582,Z989,Z989⟩,⟨(R (R Z1894 u5 5) u33 33),Z6672,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2807,(R Z7422 u77 77),Z2807,Z2807⟩,Z3762⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5794,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2162,(R Z6812 u68 68),Z2162,Z2162⟩,⟨Z2997,(R Z7706 u101 101),Z2997,Z2997⟩,Z4763⟩,⟨⟨(R u96 Z1450 96),(R Z6026 u68 68),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R Z6983 u70 70),Z2312,Z2312⟩,(R Z3206 u118 118),Z5097⟩⟩⟩,⟨⟨⟨⟨Z261,Z5152,Z261,Z261⟩,⟨(R u85 Z1510 85),(R Z6117 u71 71),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2376 112),(R Z7046 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z678,Z5362,Z678,Z678⟩,⟨(R (R Z1733 u33 33) u50 50),Z6448,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2647,(R Z7155 u71 71),Z2647,Z2647⟩,Z3561⟩,⟨⟨(R Z1041 u68 68),Z5658,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1990,(R (R Z6737 u68 68) u71 71),Z1990,Z1990⟩,⟨(R u54 Z2841 54),(R Z7460 u77 77),(R u54 Z2841 54),(R u54 Z2841 54)⟩,Z3823⟩,⟨⟨Z1341,Z5833,Z1341,Z1341⟩,⟨Z2217,(R Z6849 u68 68),Z2217,Z2217⟩,⟨Z3052,Z7753,Z3052,Z3052⟩,Z4874⟩⟩,⟨⟨⟨Z360,Z5211,Z360,Z360⟩,⟨(R u96 Z1558 96),(R Z6164 u71 71),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),(R Z7082 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3337⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5427,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u3 Z1783 3),Z6564,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R Z2677 u115 115),(R Z7201 u77 77),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3637⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z5707,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u48 Z2045 48),(R Z6760 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),(R Z7487 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3861⟩,⟨⟨Z1371,Z5869,Z1371,Z1371⟩,⟨(R u48 Z2243 48),(R Z6878 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3108,Z5001⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5245,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),(R Z6308 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2467 48),(R Z7105 u71 71),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3434⟩,⟨⟨(R Z931 u81 81),Z5505,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1850,(R Z6620 u101 101),Z1850,Z1850⟩,⟨(R u54 Z2749 54),(R Z7407 u77 77),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3697⟩,⟨⟨(R u32 Z1218 32),Z5752,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,(R Z6796 u68 68),Z2110,Z2110⟩,⟨Z2984,(R Z7609 u101 101),Z2984,Z2984⟩,Z3881⟩,⟨⟨Z1408,(R Z5978 u68 68),Z1408,Z1408⟩,⟨(R u112 Z2285 112),(R (R Z6933 u70 70) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3156,Z5064⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5287,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),Z6364,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R Z7136 u71 71),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3489⟩,⟨⟨Z1005,Z5599,Z1005,Z1005⟩,⟨(R u54 Z1930 54),Z6700,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2813 u51 51),(R Z7438 u77 77),(R Z2813 u51 51),(R Z2813 u51 51)⟩,Z3767⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5806,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2169,(R Z6829 u68 68),Z2169,Z2169⟩,⟨Z3006,(R Z7711 u101 101),Z3006,Z3006⟩,Z4773⟩,⟨⟨(R u96 Z1457 96),(R Z6048 u70 70),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2327,(R Z6992 u70 70),Z2327,Z2327⟩,Z3222,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5137,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1482,(R Z6074 u70 70),Z1482,Z1482⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7005 u70 70),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3234⟩,⟨⟨(R u75 Z594 75),Z5298,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1650 96),Z6396,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7142 u71 71),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3506⟩,⟨⟨Z1017,Z5628,Z1017,Z1017⟩,⟨Z1946,(R (R Z6714 u68 68) u70 70),Z1946,Z1946⟩,⟨Z2822,(R Z7446 u77 77),Z2822,Z2822⟩,Z3793⟩,⟨⟨Z1307,Z5812,Z1307,Z1307⟩,⟨Z2180,(R Z6835 u68 68),Z2180,Z2180⟩,⟨(R (R Z3023 u51 51) u57 57),Z7717,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4782⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5167,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1523 32),(R Z6130 u71 71),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2387 112),(R (R Z7069 u71 71) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z5387,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨Z1750,Z6512,Z1750,Z1750⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7167 u71 71),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3595⟩,⟨⟨(R u85 Z1077 85),Z5686,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2009,(R (R Z6742 u68 68) u71 71),Z2009,Z2009⟩,⟨Z2865,(R Z7471 u77 77),Z2865,Z2865⟩,Z3842⟩,⟨⟨Z1350,Z5853,Z1350,Z1350⟩,⟨Z2226,(R (R Z6856 u68 68) u101 101),Z2226,Z2226⟩,⟨Z3075,Z7786,Z3075,Z3075⟩,Z4905⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u71 71),Z5230,(R (R (R Z400 u68 68) u70 70) u71 71),(R (R (R Z400 u68 68) u70 70) u71 71)⟩,⟨(R u32 Z1573 32),(R Z6202 u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2431 112),(R Z7088 u71 71),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3380⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5459,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6588,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7261,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3656⟩,⟨⟨(R u85 Z1175 85),Z5724,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2061 112),(R (R Z6783 u68 68) u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z7515,Z2959,Z2959⟩,Z3868⟩,⟨⟨(R u75 Z1394 75),Z5887,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2255 48),(R (R (R Z6886 u70 70) u71 71) u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3130 u57 57),Z5027⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5259,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1605 96),(R Z6322 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2475 112),(R Z7121 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3447⟩,⟨⟨(R u3 Z944 3),Z5541,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z1866 u68 68),Z6640,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7413 u77 77),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3708⟩,⟨⟨(R u96 Z1238 96),Z5779,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6804 u68 68),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2989,Z7693,Z2989,Z2989⟩,Z3886⟩,⟨⟨(R u32 Z1430 32),(R (R Z6000 u68 68) u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2300,(R (R Z6939 u70 70) u77 77),Z2300,Z2300⟩,(R u54 Z3166 54),Z5069⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z5141,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R Z1491 u21 21),(R Z6090 u70 70),(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨(R u48 Z2350 48),(R Z7018 u70 70),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3252⟩,⟨⟨Z622,Z5306,Z622,Z622⟩,⟨(R u96 Z1654 96),(R Z6420 u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2556 113),(R (R Z7146 u71 71) u101 101),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3515⟩,⟨⟨Z1028,Z5645,Z1028,Z1028⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R Z6722 u68 68) u70 70),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,⟨Z2833,(R Z7451 u77 77),Z2833,Z2833⟩,Z3813⟩,⟨⟨Z1326,Z5816,Z1326,Z1326⟩,⟨Z2185,(R Z6839 u68 68),Z2185,Z2185⟩,⟨Z3035,Z7738,Z3035,Z3035⟩,Z4848⟩⟩,⟨⟨⟨Z309,Z5184,Z309,Z309⟩,⟨(R u32 Z1535 32),(R (R Z6140 u71 71) u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7074 u71 71) u77 77) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3322⟩,⟨⟨Z739,Z5408,Z739,Z739⟩,⟨(R (R Z1761 u66 66) u97 97),Z6536,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2670,(R Z7172 u71 71),Z2670,Z2670⟩,Z3616⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5699,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R (R Z2026 u71 71) u101 101),(R (R Z6747 u68 68) u71 71),(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨(R u113 Z2921 113),(R Z7476 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3852⟩,⟨⟨Z1356,Z5860,Z1356,Z1356⟩,⟨(R u75 Z2230 75),(R (R Z6861 u68 68) u101 101),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3081,Z4923⟩⟩,⟨⟨⟨Z459,Z5236,Z459,Z459⟩,⟨(R u32 Z1577 32),Z6224,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2435 112),(R Z7096 u71 71),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3399⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5479,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1828,Z6600,Z1828,Z1828⟩,⟨(R u49 Z2698 49),(R Z7268 u101 101),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3666⟩,⟨⟨(R u85 Z1187 85),Z5741,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2079,(R (R Z6787 u68 68) u77 77),Z2079,Z2079⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7542 u101 101),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3874⟩,⟨⟨(R u75 Z1398 75),Z5951,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u112 Z2269 112),(R (R Z6892 u70 70) u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3145,Z5057⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5263,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1628 32),(R Z6336 u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2479 112),(R Z7127 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3454⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5557,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1870 u68 68),Z6664,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2795,(R Z7419 u77 77),Z2795,Z2795⟩,Z3759⟩,⟨⟨Z1255,Z5789,Z1255,Z1255⟩,⟨Z2145,(R Z6809 u68 68),Z2145,Z2145⟩,⟨Z2994,Z7702,Z2994,Z2994⟩,Z4757⟩,⟨⟨(R u96 Z1444 96),(R Z6018 u68 68),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2308,(R Z6961 u70 70),Z2308,Z2308⟩,Z3181,Z5077⟩⟩⟩,⟨⟨⟨⟨Z159,Z5145,Z159,Z159⟩,⟨(R u85 Z1503 85),(R Z6102 u71 71),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2361 48),(R Z7040 u71 71),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3262⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5310,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1658 96),Z6440,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2628,(R (R Z7151 u71 71) u101 101),Z2628,Z2628⟩,Z3557⟩,⟨⟨(R Z1038 u68 68),Z5653,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1980,(R (R (R Z6733 u68 68) u71 71) u77 77),Z1980,Z1980⟩,⟨(R Z2838 u115 115),(R Z7457 u77 77),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3820⟩,⟨⟨Z1338,Z5827,Z1338,Z1338⟩,⟨Z2189,(R Z6845 u68 68),Z2189,Z2189⟩,⟨(R Z3049 u115 115),(R Z7745 u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4869⟩⟩,⟨⟨⟨Z356,Z5192,Z356,Z356⟩,⟨(R u96 Z1549 96),(R Z6158 u71 71),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),(R (R Z7079 u71 71) u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3331⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5414,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨Z1770,Z6548,Z1770,Z1770⟩,⟨Z2674,(R Z7196 u77 77),Z2674,Z2674⟩,Z3620⟩,⟨⟨(R u54 Z1114 54),Z5704,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u48 Z2032 48),(R Z6755 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),(R Z7484 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3858⟩,⟨⟨Z1360,Z5866,Z1360,Z1360⟩,⟨(R u75 Z2235 75),(R Z6867 u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3103,Z4933⟩⟩,⟨⟨⟨Z478,Z5242,Z478,Z478⟩,⟨(R u32 Z1581 32),(R Z6298 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2458 48),(R Z7100 u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3420⟩,⟨⟨Z922,Z5499,Z922,Z922⟩,⟨Z1845,(R Z6608 u101 101),Z1845,Z1845⟩,⟨(R u54 Z2736 54),(R (R Z7403 u77 77) u101 101),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3680⟩,⟨⟨(R u32 Z1209 32),Z5745,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6792 u68 68) u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2979,(R Z7580 u101 101),Z2979,Z2979⟩,Z3878⟩,⟨⟨(R u75 Z1403 75),(R Z5962 u68 68),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u112 Z2279 112),(R (R Z6900 u70 70) u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3153,Z5061⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5267,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1642 32),(R Z6344 u77 77),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R Z7133 u71 71),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3462⟩,⟨⟨Z992,Z5583,Z992,Z992⟩,⟨(R (R Z1896 u5 5) u33 33),Z6692,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2808 u51 51),(R Z7434 u77 77),(R Z2808 u51 51),(R Z2808 u51 51)⟩,Z3763⟩,⟨⟨Z1281,Z5798,Z1281,Z1281⟩,⟨Z2164,(R Z6815 u68 68),Z2164,Z2164⟩,⟨Z2998,(R Z7708 u101 101),Z2998,Z2998⟩,Z4769⟩,⟨⟨(R u96 Z1451 96),(R Z6028 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2313,(R (R Z6984 u70 70) u101 101),Z2313,Z2313⟩,(R Z3208 u118 118),Z5103⟩⟩⟩,⟨⟨⟨⟨Z262,Z5158,Z262,Z262⟩,⟨(R Z1515 u77 77),(R Z6118 u71 71),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2377 112),(R Z7047 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z694,Z5364,Z694,Z694⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6496,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2648,(R Z7156 u71 71),Z2648,Z2648⟩,Z3564⟩,⟨⟨(R u85 Z1070 85),Z5671,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1991,(R (R Z6738 u68 68) u71 71),Z1991,Z1991⟩,⟨(R u54 Z2843 54),(R (R Z7466 u77 77) u101 101),(R u54 Z2843 54),(R u54 Z2843 54)⟩,Z3829⟩,⟨⟨Z1342,Z5835,Z1342,Z1342⟩,⟨Z2218,(R Z6850 u68 68),Z2218,Z2218⟩,⟨Z3054,(R Z7769 u101 101),Z3054,Z3054⟩,Z4875⟩⟩,⟨⟨⟨Z375,Z5217,Z375,Z375⟩,⟨(R u96 Z1560 96),(R Z6166 u71 71),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2411 48),(R Z7084 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3339⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5429,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6568,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R Z2678 u115 115),Z7206,(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3639⟩,⟨⟨Z1148,Z5712,Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R Z6761 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2937 113),(R Z7488 u77 77),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3862⟩,⟨⟨Z1375,Z5870,Z1375,Z1375⟩,⟨(R u48 Z2247 48),(R Z6879 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3109,Z5003⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5247,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1601 96),(R Z6310 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2471 48),(R Z7106 u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3436⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5508,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1852,(R Z6624 u101 101),Z1852,Z1852⟩,⟨(R u54 Z2750 54),(R Z7408 u77 77),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3701⟩,⟨⟨(R u32 Z1219 32),Z5757,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2115,(R Z6797 u68 68),Z2115,Z2115⟩,⟨Z2985,(R Z7610 u101 101),Z2985,Z2985⟩,Z3882⟩,⟨⟨(R u32 Z1419 32),(R Z5986 u68 68),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2286 112),(R (R Z6935 u70 70) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3157,Z5065⟩⟩,⟨⟨⟨Z565,Z5288,Z565,Z565⟩,⟨(R u96 Z1646 96),(R Z6372 u101 101),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7137 u71 71) u101 101),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3491⟩,⟨⟨Z1008,Z5603,Z1008,Z1008⟩,⟨Z1931,Z6704,Z1931,Z1931⟩,⟨Z2815,(R Z7440 u77 77),Z2815,Z2815⟩,Z3769⟩,⟨⟨(R Z1302 u81 81),Z5807,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2170,(R Z6830 u68 68),Z2170,Z2170⟩,⟨Z3009,Z7712,Z3009,Z3009⟩,Z4776⟩,⟨⟨(R u96 Z1458 96),(R Z6052 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2333,(R (R Z6993 u70 70) u101 101),Z2333,Z2333⟩,Z3225,Z5120⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25058 ok25058)
