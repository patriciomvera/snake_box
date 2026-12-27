import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s28394 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 7526974227183351070744) (lf 22541666230281) (lf 22541666230281)) (node (lf 64324987297813) (lf 134151224066062) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 8707809035685718540300) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 13556596774) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47282624069655) (lf 7527046286976412385308) (lf 47282624069655) (lf 47282624069655)) (node (lf 67623924949035) (lf 129753177489446) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401625) (lf 134148204068878) (lf 5973401625) (lf 5973401625)) (node (lf 138004481663163) (lf 909824988243640370) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270365) (lf 8855274911780210950174) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 76968364179464) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 90166933094422) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 1108000964973756498) (lf 3359007) (lf 3359007))) (node (node (lf 103915460059301) (lf 8043681238323460374586) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921925) (lf 1108019656671526920) (lf 44535388921925) (lf 44535388921925)) (node (lf 974953) (lf 9076680874462378754074) (lf 974953) (lf 974953)) (lf 3441021))) (node (node (node (lf 112711552868493) (lf 6641584554839210524696) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759956) (lf 1062938032678469652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 909808493555515406) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150688575524852891828) (lf 1108015258624950310) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 50029859676187) (lf 8855274910680699322396) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001528610987) (lf 11409825834) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711884953) (lf 801722100888158228) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245757) (lf 9003074055346641010738) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 125355869667493) (lf 9371927861033094037534) (lf 125355869667493) (lf 125355869667493)) (node (lf 1548473) (lf 180232) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 945863679390810134) (lf 8523604055) (lf 8523604055)) (node (lf 3359035) (lf 1108019656671527016) (lf 3359035) (lf 3359035))) (node (node (lf 1433647) (lf 88520618311688) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 7748299120674179547148) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 137449289236506) (lf 68727060930637) (lf 68727060930637)) (lf 7895891089861657165840))) (node (node (node (lf 26939175854093) (lf 7527091320773662916632) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107989974287311026) (lf 88521021112346) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 117112149942421) (lf 311310) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050661371822294) (lf 107763548586026) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 33537051025429) (lf 6715371534432717832222) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107771) (lf 1126007669787672644) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825608357357895706) (lf 7748434233061047418900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099733975230) (lf 1062957271447568452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101166882300068) (lf 7379508371979579588652) (lf 101166882300068) (lf 101166882300068)) (node (lf 116561924391109) (lf 801734195516096520) (lf 116561924391109) (lf 116561924391109)) (node (lf 778329) (lf 851990) (lf 778329) (lf 778329)) (lf 3490125)) (node (node (lf 7583703057) (lf 738678858970333196) (lf 7583703057) (lf 7583703057)) (node (lf 8707854107422429315212) (lf 882782497342275596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 882795693897973796) (lf 132507057627309) (lf 132507057627309)) (lf 7526983229984559317008))) (node (node (node (lf 46181367611413) (lf 7526983236581629083676) (lf 46181367611413) (lf 46181367611413)) (node (lf 12416622761) (lf 765702107411333156) (lf 12416622761) (lf 12416622761)) (node (lf 48934106587159) (lf 1098986069003108366) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827377979483) (lf 1098971775352242218) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8117414157133615890572) (lf 7600869293167915466782) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228341815) (lf 1126015364221583442) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 115458653700116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408145) (lf 1062960569982451786) (lf 3408145) (lf 3408145))) (node (node (lf 128655344107691) (lf 9150485875051465343020) (lf 128655344107691) (lf 128655344107691)) (node (lf 14564270277) (lf 1098989367538040840) (lf 14564270277) (lf 14564270277)) (node (lf 1810593) (lf 1062934181702844442) (lf 1810593) (lf 1810593)) (lf 3514795)) (node (node (lf 102816619602099) (lf 1107962482066202636) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448841) (lf 7453286323483111211020) (lf 5436448841) (lf 5436448841)) (node (lf 140753663525072) (lf 1125993373518610470) (lf 140753663525072) (lf 140753663525072)) (lf 7527055287578597376016)))) (node (node (node (node (lf 21991843299337) (lf 6198817661073102192664) (lf 21991843299337) (lf 21991843299337)) (node (lf 101716973740181) (lf 693635715132768276) (lf 101716973740181) (lf 101716973740181)) (node (lf 6040485971) (lf 1062926485121990668) (lf 6040485971) (lf 6040485971)) (node (lf 65978550091828) (lf 1062964968028782630) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 31337759301653) (lf 6862972507520915324956) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558541550665754) (lf 134151224066086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 16375513102) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034554964132026) (lf 9076707909254282559538) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319069) (lf 8043681222930297585694) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 738671705165299720) (lf 516153) (lf 516153)) (node (lf 14832853149) (lf 6979633174) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 9224435001823744327762) (lf 3490079) (lf 3490079))) (node (node (lf 130303739125901) (lf 8043744288718243676218) (lf 130303739125901) (lf 130303739125901)) (node (lf 59929625469003) (lf 909804095508955148) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584161865) (lf 945840591123136538) (lf 7584161865) (lf 7584161865)) (lf 3359103))) (node (node (node (lf 112161729937549) (lf 7895963151853741735960) (lf 112161729937549) (lf 112161729937549)) (node (lf 1499191) (lf 1125988427461771284) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1098959680723648526) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827109511255) (lf 16778215462) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 49480036745243) (lf 8043681221830785957916) (lf 49480036745243) (lf 49480036745243)) (node (lf 138001260109979) (lf 882803394304573490) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398278171) (lf 1062930883167961108) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345131228) (lf 135251876560946) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691323431) (lf 7822230227550390878248) (lf 3691323431) (lf 3691323431)) (node (lf 1515681) (lf 90162503909384) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 1107993268392067094) (lf 8523603999) (lf 8523603999)) (node (lf 3440961) (lf 135255768875116) (lf 3440961) (lf 3440961))) (node (node (lf 34637770743823) (lf 10804838408) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793849485) (lf 9224038646573628030988) (lf 121509793849485) (lf 121509793849485)) (node (lf 61579966644268) (lf 945846087204519972) (lf 61579966644268) (lf 61579966644268)) (lf 5829873768000938803216))) (node (node (node (lf 82209907429036952849072136) (lf 9371765728147973521432) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 909815645750247450) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771093) (lf 945849385739436046) (lf 134704738771093) (lf 134704738771093)) (node (lf 2039929) (lf 7748542331546732412970) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 8043537107742221467678) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 111059332300874) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139083) (lf 7748515297854340235284) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056893) (lf 1126007667170279492) (lf 1056893) (lf 1056893))) (node (node (lf 101166882300068) (lf 7896017206044386557996) (lf 101166882300068) (lf 101166882300068)) (node (lf 14430101705) (lf 93465468026888) (lf 14430101705) (lf 14430101705)) (node (lf 761937) (lf 15838576662) (lf 761937) (lf 761937)) (lf 3391829)) (node (node (lf 16174686383) (lf 801729253753634828) (lf 16174686383) (lf 16174686383)) (node (lf 52232104534031) (lf 9395552268) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127393965) (lf 1062939679261524004) (lf 139104127393965) (lf 139104127393965)) (lf 6420241635954756255760))) (node (node (node (lf 117110136348821) (lf 8043492070646436053020) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622825) (lf 90170758856740) (lf 16711622825) (lf 16711622825)) (node (lf 12618104422856315822102) (lf 1062960569982205966) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69277555056730) (lf 9224434979833511772202) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 52228882915351) (lf 7379517371482252951582) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309023) (lf 134151224066152) (lf 4228309023) (lf 4228309023)) (node (lf 9224362949183415074970) (lf 1107966880113295380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522833) (lf 1126010965705162826) (lf 3522833) (lf 3522833))) (node (node (lf 24741897609229) (lf 9150666019036560490540) (lf 24741897609229) (lf 24741897609229)) (node (lf 5235114059) (lf 14093533192) (lf 5235114059) (lf 5235114059)) (node (lf 9445732885817342951584) (lf 1125984577425555482) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3482023)) (node (node (lf 102266796671155) (lf 10804707342) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436416017) (lf 9002812825677532119052) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 1062947375842476070) (lf 16577896691) (lf 16577896691)) (lf 9150404794865009737744)))) (node (node (node (node (lf 1155085) (lf 6862900447727854010392) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 141297176592404) (lf 134702322573477) (lf 134702322573477)) (node (lf 119861130461395) (lf 129751768203276) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104933028021) (lf 1126015363751493670) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107194376) (lf 6862999529118679597084) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001394393267) (lf 801734202965245994) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384969) (lf 1126034055449444366) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084845) (lf 115460666966066) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 29140078370853) (lf 7896134291938117009438) (lf 29140078370853) (lf 29140078370853)) (node (lf 466993) (lf 81370839941128) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 135247849373718) (lf 16980353229) (lf 16980353229)) (node (lf 3391789) (lf 9224471030620763357266) (lf 3391789) (lf 3391789))) (node (node (lf 130303739076749) (lf 9371927876426256826426) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 1098955282677088268) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129453998121) (lf 1098962979259219994) (lf 62129453998121) (lf 62129453998121)) (lf 3506559))) (node (node (node (lf 43432789811215) (lf 7822194189957278826520) (lf 43432789811215) (lf 43432789811215)) (node (lf 30239992635415) (lf 107762944606230) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762089264516544363790356) (lf 180238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204444672243) (lf 7231925411090868355114) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 120409073901723) (lf 8043735265026314502172) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 1098976176418750514) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626341195859) (lf 1125981278890672148) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872510601273245884) (lf 7748542345840383574084) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 26940786663461) (lf 7600878305864728363048) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 107756703236104) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 13556596758) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 137455329034356) (lf 3547567) (lf 3547567))) (node (node (lf 11812593834) (lf 115459526115336) (lf 11812593834) (lf 11812593834)) (node (lf 130306155323533) (lf 9395421196) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639757) (lf 1098968476816818212) (lf 139104127639757) (lf 139104127639757)) (lf 7822122127965194256400))) (node (node (node (lf 936845490254913676) (lf 7896134288639582126104) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8120639541) (lf 88521021653018) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 1107978974740693006) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445145505848) (lf 9002920928561263624234) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86322065875085) (lf 7527046288075924013086) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 1107996569813041226) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 9224254823753788719124) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105597) (lf 135253084520516) (lf 2105597) (lf 2105597))) (node (node (lf 3087368235) (lf 9371756731943835041836) (lf 3087368235) (lf 3087368235)) (node (lf 14362984648) (lf 11945787400) (lf 14362984648) (lf 14362984648)) (node (lf 1056849) (lf 1108019656671526934) (lf 1056849) (lf 1056849)) (lf 3424599)) (node (node (lf 11879653521) (lf 945832893064945676) (lf 11879653521) (lf 11879653521)) (node (lf 14027448523) (lf 6567806579146423091212) (lf 14027448523) (lf 14027448523)) (node (lf 9298240007368015970476) (lf 137449960325156) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 7379472327789397770256))) (node (node (node (lf 116560313417877) (lf 9371657643955939688476) (lf 116560313417877) (lf 116560313417877)) (node (lf 33539064422427) (lf 93469293232166) (lf 33539064422427) (lf 33539064422427)) (node (lf 14967038163) (lf 1126010965704917006) (lf 14967038163) (lf 14967038163)) (node (lf 140204713140459) (lf 9224471008630530801706) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86441664369572614550798358) (lf 9150404802561591132190) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 15839010924) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 134150351650836) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 135253487173706) (lf 3490073) (lf 3490073))) (node (node (lf 33538124849165) (lf 7896026217641687826484) (lf 33538124849165) (lf 33538124849165)) (node (lf 129207314784459) (lf 134148204068872) (lf 129207314784459) (lf 129207314784459)) (node (lf 16242262244) (lf 7231925402294775332890) (lf 16242262244) (lf 16242262244)) (lf 3424633)) (node (node (lf 133053390700723) (lf 93469293232142) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948559) (lf 107761535320076) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 107759119400998) (lf 16846348531) (lf 16846348531)) (lf 7822338300747308433424)))) (node (node (node (node (lf 42334217805837) (lf 8043492068447412797464) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996881045) (lf 909808493555621908) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 137448349712396) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 135247849914406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972878685320454292) (lf 7379535384781250838556) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 105015911276715) (lf 945849391041364010) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885013) (lf 693635709025861652) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792889672658288700) (lf 11946229810) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 99517413531813) (lf 8855401012569777553438) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564861) (lf 1107966880112607240) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 93465468026902) (lf 6376087631) (lf 6376087631)) (node (lf 3391797) (lf 1126029657402867816) (lf 3391797) (lf 3391797))) (node (node (lf 8707655931444491223180) (lf 111061479989322) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 666609713215078412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846250187) (lf 9076861018447473901594) (lf 16846250187) (lf 16846250187)) (lf 6198790635077291409424))) (node (node (node (lf 42884040622095) (lf 8043564126041450856472) (lf 42884040622095) (lf 42884040622095)) (node (lf 93696104730989123407855638) (lf 1318934) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530389) (lf 765702099425329166) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204444672183) (lf 7453367404769078444074) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119859250954395) (lf 9298140883638609985564) (lf 119859250954395) (lf 119859250954395)) (node (lf 1548349) (lf 107762944901188) (lf 1548349) (lf 1548349)) (node (lf 50033349713947) (lf 765693307493105684) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186634616894) (lf 945863680867319876) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 57727112241161) (lf 6641611587432091074604) (lf 57727112241161) (lf 57727112241161)) (node (lf 5637767237) (lf 311304) (lf 5637767237) (lf 5637767237)) (node (lf 17114587343) (lf 1062964968028782614) (lf 17114587343) (lf 17114587343)) (lf 3457353)) (node (node (lf 7583703087) (lf 88520081391628) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 84671790792716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 7453250307880231714852) (lf 132507057823949) (lf 132507057823949)) (lf 6420178585559972954128))) (node (node (node (lf 46731190542357) (lf 6420178592157042720796) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 1098966830100152346) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 909834881834975246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445854497302812229816) (lf 115460130095146) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506572230797) (lf 6862972508620426952734) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091061) (lf 1098993768604794962) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 111060607123476) (lf 138003407855819) (lf 138003407855819)) (node (lf 3482023) (lf 8707809069770579001418) (lf 3482023) (lf 3482023))) (node (node (lf 129205167038635) (lf 8855274919476792344620) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532535098593321028) (lf 1098986069003108360) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1827025) (lf 801725399423041562) (lf 1827025) (lf 1827025)) (lf 3408225)) (node (node (lf 32439284441139) (lf 88520082128908) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 93467883945996) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132188794928) (lf 93465468026918) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 8043555114444149587984))) (node (node (node (lf 47832447000599) (lf 8043537106642709839900) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624193450035) (lf 111061479538726) (lf 67624193450035) (lf 67624193450035)) (node (lf 1777753) (lf 1098993765584617486) (lf 1777753) (lf 1777753)) (node (lf 139105067032763) (lf 107764085456946) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 999903581619609754) (lf 7600896314765679738910) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325179) (lf 16510099574) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 9224470996535902896148) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 9224480033421971603530) (lf 3440925) (lf 3440925))) (node (node (lf 90673421238059478307602444) (lf 8043618185729653817398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128656686547147) (lf 1099008059235991560) (lf 128656686547147) (lf 128656686547147)) (node (lf 16443547845) (lf 7453367395972985421850) (lf 16443547845) (lf 16443547845)) (lf 3539321)) (node (node (lf 64325524299827) (lf 115459526115342) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432081) (lf 111060070252556) (lf 14027432081) (lf 14027432081)) (node (lf 16846315699) (lf 1107993268392067110) (lf 16846315699) (lf 16846315699)) (lf 5829873772398985314328))))) (node (node (node (node (node (lf 40133852274697) (lf 7895909108658213191704) (lf 40133852274697) (lf 40133852274697)) (node (lf 93091568025198314593337364) (lf 135250735710222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 50033618231379) (lf 115458116829196) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 1107996566926999590) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47282624118807) (lf 7822194192156302082076) (lf 47282624118807) (lf 47282624118807)) (node (lf 67623924949019) (lf 1318950) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 135247849914382) (lf 5973385289) (lf 5973385289)) (node (lf 9372081034555501134042) (lf 8707773027779420438578) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 270361) (lf 9150422816960100646942) (lf 270361) (lf 270361)) (node (lf 17114325167) (lf 76972793364488) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 11006148630) (lf 14832853205) (lf 14832853205)) (node (lf 3408159) (lf 1126015363751673938) (lf 3408159) (lf 3408159))) (node (node (lf 95119232770189) (lf 8043699252721969889338) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688581) (lf 1126035154961088520) (lf 51132458688581) (lf 51132458688581)) (node (lf 860199) (lf 9224254827052323602458) (lf 860199) (lf 860199)) (lf 3473789))) (node (node (node (lf 112711552966797) (lf 6715371531134182948888) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 10805739540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 945837291111350286) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298262528114529304756) (lf 1126029657402867750) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 50031738724379) (lf 9150422815860589019164) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001528610971) (lf 1098971778372239402) (lf 138001528610971) (lf 138001528610971)) (node (lf 9150562459341049888920) (lf 882786895388786708) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067180221) (lf 9076861031641613434930) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125356406538405) (lf 6420241649148895789096) (lf 125356406538405) (lf 125356406538405)) (node (lf 1548465) (lf 135247849242632) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 107759119400982) (lf 6376054815) (lf 6376054815)) (node (lf 3522875) (lf 1126034055449444456) (lf 3522875) (lf 3522875))) (node (node (lf 26941189349391) (lf 10804707336) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871749) (lf 8707529812508821061644) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 9076897047244492931098) (lf 68727060930605) (lf 68727060930605)) (lf 8043465042451602014224))) (node (node (node (lf 44531361882121) (lf 7896026202248525037592) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974287311026) (lf 765700457674129434) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 134704470319253) (lf 134148203528206) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144050661371822262) (lf 9002893906963499352106) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 51129237069845) (lf 6862945487022662680606) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074909) (lf 945866983227408458) (lf 4094074909) (lf 4094074909)) (node (lf 121510733439179) (lf 801722104512135188) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153061709118423230) (lf 13154189380) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 11812544676) (lf 7527082324569524437036) (lf 11812544676) (lf 11812544676)) (node (lf 125358017413317) (lf 882798990016725000) (lf 125358017413317) (lf 125358017413317)) (node (lf 778321) (lf 134148204068886) (lf 778321) (lf 778321)) (lf 3539277)) (node (node (lf 11879702701) (lf 1157515273583230988) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898083468) (lf 945832893064986636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 107763145932836) (lf 139104127590605) (lf 139104127590605)) (lf 8043492064049366286352))) (node (node (node (lf 46182978224149) (lf 7600770212876601507868) (lf 46182978224149) (lf 46182978224149)) (node (lf 12416622745) (lf 801730904430362660) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470487) (lf 1107993268392067086) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827377979451) (lf 1107978974741200938) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1302559) (lf 7896017198347805163550) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 129753177489512) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 1062930883168501780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3440913) (lf 13556842570) (lf 3440913) (lf 3440913))) (node (node (lf 128655344124075) (lf 7822338316140471222316) (lf 128655344124075) (lf 128655344124075)) (node (lf 118761216090308) (lf 1126010965704917000) (lf 118761216090308) (lf 118761216090308)) (node (lf 1777873) (lf 10335076378) (lf 1777873) (lf 1777873)) (lf 3539297)) (node (node (lf 133602945179827) (lf 1107974028415385612) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965261) (lf 7748434228663000907788) (lf 7583965261) (lf 7583965261)) (node (lf 140753663525040) (lf 882803388063301670) (lf 140753663525040) (lf 140753663525040)) (lf 8043564121643404345360)))) (node (node (node (node (lf 39584029343753) (lf 6346391613663047041048) (lf 39584029343753) (lf 39584029343753)) (node (lf 103915996995749) (lf 738678859507204116) (lf 103915996995749) (lf 103915996995749)) (node (lf 6040502355) (lf 9396092940) (lf 6040502355) (lf 6040502355)) (node (lf 68177573347380) (lf 14093533222) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 48932092846101) (lf 7527055294175667142684) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550600218) (lf 135247849373729) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 16509747214) (lf 5973286937) (lf 5973286937)) (node (lf 9298289549712696230074) (lf 9224281861844227407922) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319065) (lf 7600977379558972555294) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 81366410756104) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 129749620146198) (lf 14832804045) (lf 14832804045)) (node (lf 3522847) (lf 134154512400466) (lf 3522847) (lf 3522847))) (node (node (lf 97318390243469) (lf 8855419042361449857082) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 945832893064790028) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047028777) (lf 115459056353306) (lf 7047028777) (lf 7047028777)) (lf 3383707))) (node (node (node (lf 112161730035853) (lf 6420241640352802766872) (lf 112161730035853) (lf 112161730035853)) (node (lf 31339772796967) (lf 10804838422) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045637) (lf 90162369576974) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827109511223) (lf 1108019656671526950) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 49481915793435) (lf 7822338307344378200092) (lf 49481915793435) (lf 49481915793435)) (node (lf 138001260044443) (lf 909824992068845618) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398212635) (lf 9932423188) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131196) (lf 137450899849266) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3691372583) (lf 8855247895680004816936) (lf 3691372583) (lf 3691372583)) (node (lf 1450145) (lf 882795691481792520) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 945866977925742614) (lf 14967070935) (lf 14967070935)) (node (lf 3473729) (lf 137454792163436) (lf 3473729) (lf 3473729))) (node (node (lf 11142112670088899641358) (lf 97867339808776) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 130305886871693) (lf 909804095509020684) (lf 130305886871693) (lf 130305886871693)) (node (lf 68177036410924) (lf 90166933110820) (lf 68177036410924) (lf 68177036410924)) (lf 6420169578360718196752))) (node (node (node (lf 82209907429036952849055752) (lf 8043618169236979400728) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 909811795781828634) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206597) (lf 93465468026894) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393833) (lf 909820590197129258) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280084) (lf 6420241643651337650206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 1062960573539254346) (lf 8389107741) (lf 8389107741)) (node (lf 121510733373595) (lf 882786897804951572) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 129755526299716) (lf 1056889) (lf 1056889))) (node (node (lf 1400875) (lf 8043591158634331406380) (lf 1400875) (lf 1400875)) (node (lf 1695945) (lf 1062942977795899400) (lf 1695945) (lf 1695945)) (node (lf 1056861) (lf 16375513110) (lf 1056861) (lf 1056861)) (lf 3424597)) (node (node (lf 11879686313) (lf 882794047046451212) (lf 11879686313) (lf 11879686313)) (node (lf 1504253957957607498) (lf 1098955282677284876) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 9298240007368016167116) (lf 11006705700) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 6641602564839673528336))) (node (node (node (lf 98966516727957) (lf 8855148809891132719132) (lf 98966516727957) (lf 98966516727957)) (node (lf 16711622809) (lf 1062939682818326564) (lf 16711622809) (lf 16711622809)) (node (lf 14564384979) (lf 13556596750) (lf 14564384979) (lf 14564384979)) (node (lf 68177976049722) (lf 134151828045866) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 34636696870927) (lf 7600878300367170224158) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341879) (lf 134149076582504) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956382669815962) (lf 1125981278891212820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408153) (lf 129755928952906) (lf 3408153) (lf 3408153))) (node (node (lf 59926403964965) (lf 7600878309163263246382) (lf 59926403964965) (lf 59926403964965)) (node (lf 6040420427) (lf 1098993765584617480) (lf 6040420427) (lf 6040420427)) (node (lf 1925349) (lf 7231889373497756303386) (lf 1925349) (lf 1925349)) (lf 3506545)) (node (node (lf 1089973376620331187) (lf 88521021014030) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7583965201) (lf 9076599801972504543244) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 11945787430) (lf 16846332147) (lf 16846332147)) (lf 8043618164838932889616)))) (node (node (node (node (lf 24740957921293) (lf 7526983234382605828120) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322573461) (lf 765700457271476244) (lf 134702322573461) (lf 134702322573461)) (node (lf 133055269994707) (lf 9224434963340837355532) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905641205941) (lf 129749620686886) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 119309428007061) (lf 8043591149838238384156) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399583387) (lf 882798996258062378) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 81366410772500) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084797) (lf 9002956961756329164850) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 2953117733) (lf 8043708244528061857822) (lf 2953117733) (lf 2953117733)) (node (lf 1056825) (lf 1062930883167813640) (lf 1056825) (lf 1056825)) (node (lf 14832738461) (lf 882798990016725014) (lf 14832738461) (lf 14832738461)) (node (lf 3506477) (lf 15838576744) (lf 3506477) (lf 3506477))) (node (node (lf 130304812884109) (lf 88520082333708) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 1107962482066046988) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 1107970178648178714) (lf 16846266603) (lf 16846266603)) (lf 3539327))) (node (node (node (lf 43433863553039) (lf 7895981166252251250712) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258023) (lf 111055640731670) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400632852) (lf 945840589646282766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775538391) (lf 801734199140040746) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 102265185861787) (lf 8043744272225569259548) (lf 102265185861787) (lf 102265185861787)) (node (lf 9224227824150619963546) (lf 1107983375673507890) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909905947) (lf 7231889370199221420052) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 909834883848290372) (lf 2089087) (lf 2089087))) (node (node (lf 31338833174565) (lf 7896026211044618059816) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 115454224154632) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 1098989367538040854) (lf 14967038159) (lf 14967038159)) (node (lf 3375433) (lf 137455463252086) (lf 3375433) (lf 3375433))) (node (node (lf 104465417232554) (lf 10805379080) (lf 104465417232554) (lf 104465417232554)) (node (lf 121509793800333) (lf 1125976880844029964) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 1107975676205776932) (lf 139104127639725) (lf 139104127639725)) (lf 8043483056850111528976))) (node (node (node (lf 114361021759633) (lf 8855401009271242670104) (lf 114361021759633) (lf 114361021759633)) (node (lf 3825541145) (lf 1062934181702803482) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 909824986230177806) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113643749955257345633878072) (lf 9224281857446180896810) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103914386186389) (lf 8043555122140730982430) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091067) (lf 1126010968322555978) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 7748542319452104507412) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105593) (lf 137452107808836) (lf 2105593) (lf 2105593))) (node (node (lf 3892674603) (lf 7379535393577343860780) (lf 3892674603) (lf 3892674603)) (node (lf 1646665) (lf 1107983372787269640) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 1126034055449444374) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359067)) (node (node (lf 16174686377) (lf 945844441829752844) (lf 16174686377) (lf 16174686377)) (node (lf 14966972619) (lf 7453250294686092181516) (lf 14966972619) (lf 14966972619)) (node (lf 9298226494919463764140) (lf 801734195516096550) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 7600833256674315042832))) (node (node (node (lf 954862087519273109) (lf 6641584557038233780252) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 67624059232283) (lf 141298653020198) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577650899) (lf 115455700910094) (lf 16577650899) (lf 16577650899)) (node (lf 140204713140443) (lf 7748515314347014651954) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 86441664369572614550798350) (lf 9371765731446508404766) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325111) (lf 1126029660020228204) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 135249863294996) (lf 8389369947) (lf 8389369947)) (node (lf 3522841) (lf 137452510462026) (lf 3522841) (lf 3522841))) (node (node (lf 59926403915789) (lf 7822257255745224917044) (lf 59926403915789) (lf 59926403915789)) (node (lf 129207314800843) (lf 135247849914376) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443613413) (lf 7748434236359582302234) (lf 16443613413) (lf 16443613413)) (lf 3449251)) (node (node (lf 1482805) (lf 97867339808782) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 7748542315054057996300) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 1062957271447273510) (lf 16577880275) (lf 16577880275)) (lf 8043708236831480463376)))) (node (node (node (node (lf 41783321034765) (lf 8855148807692109463576) (lf 41783321034765) (lf 41783321034765)) (node (lf 134702322458773) (lf 909815645347594260) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 9076897039547911536652) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664330421) (lf 137447141605414) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118759605141657) (lf 7527109337371195686940) (lf 118759605141657) (lf 118759605141657)) (node (lf 105015911276699) (lf 93469293740074) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 738671705299648532) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672121417788) (lf 1098976173398753330) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125906229502117) (lf 8855419026968287068190) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564857) (lf 2550317064) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 11408850966) (lf 8523604059) (lf 8523604059)) (node (lf 3424565) (lf 16375513192) (lf 3424565) (lf 3424565))) (node (node (lf 8707709976289488486540) (lf 137449759055994) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 6272559594774731063308) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250155) (lf 9224434971037418749978) (lf 16846250155) (lf 16846250155)) (lf 6346364587667236257808))) (node (node (node (lf 42884040736783) (lf 6715425574329711493144) (lf 42884040736783) (lf 42884040736783)) (node (lf 135802102669491) (lf 135247849332758) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330785989) (lf 90166933094414) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775308983) (lf 7748515309948968140842) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 119859250970779) (lf 9371927859933582409756) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094124085) (lf 107760797417540) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694811) (lf 9002776801278559600660) (lf 67626072694811) (lf 67626072694811)) (node (lf 14093889002893577273406) (lf 8707809066472044118084) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 57727112224777) (lf 7527055302971760164908) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 134148203528200) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 14093533206) (lf 14966972575) (lf 14966972575)) (lf 3539273)) (node (node (lf 3288702993) (lf 725160913262510092) (lf 3288702993) (lf 3288702993)) (node (lf 8117504253868195217548) (lf 9224065668171392303116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 765702103586127908) (lf 132507057823917) (lf 132507057823917)) (lf 6641539514444890226704))) (node (node (node (lf 46732801155093) (lf 6641539521041959993372) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639145) (lf 1107974029354909722) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834291348) (lf 107759119400974) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410315055288) (lf 9002956957358282653738) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 103914386137229) (lf 8043564129339985739806) (lf 103914386137229) (lf 103914386137229)) (node (lf 12684992669) (lf 1108000967859552338) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 9002920916466635718676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 115462277578826) (lf 3514795) (lf 3514795))) (node (node (lf 129205167055019) (lf 7896107278036934131756) (lf 129205167055019) (lf 129205167055019)) (node (lf 12101460473106039078920) (lf 1126007667169984520) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1826977) (lf 909811792090546202) (lf 1826977) (lf 1826977)) (lf 3440993)) (node (node (lf 3624304691) (lf 1062938032141598732) (lf 3624304691) (lf 3624304691)) (node (lf 5436465225) (lf 9002776796880513089548) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161131920359472) (lf 1062942977795899430) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 8855211853688846254096))) (node (node (node (lf 47832447049751) (lf 9297915703657241051164) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576050203) (lf 115459526115366) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401685) (lf 1126015363751493646) (lf 5973401685) (lf 5973401685)) (node (lf 140204578791643) (lf 9002893911361545863218) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 122058542678175) (lf 7822257243650597011486) (lf 122058542678175) (lf 122058542678175)) (node (lf 12819292335) (lf 16509837430) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 84669374873622) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 1062964968028962898) (lf 3473693) (lf 3473693))) (node (node (lf 97318390292645) (lf 9150512902146787754038) (lf 97318390292645) (lf 97318390292645)) (node (lf 128657491853515) (lf 16375513096) (lf 128657491853515) (lf 128657491853515)) (node (lf 16443547813) (lf 7748515301152875118618) (lf 16443547813) (lf 16443547813)) (lf 3375485)) (node (node (lf 29140480991253) (lf 10805379086) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 9076707888363561631756) (lf 16174948553) (lf 16174948553)) (node (lf 16309182643) (lf 1126007667169984550) (lf 16309182643) (lf 16309182643)) (lf 6198808653873847435288))))) (node (node (node (node (node (lf 40134926016521) (lf 8043483061248158040088) (lf 40134926016521) (lf 40134926016521)) (node (lf 93091568025198314593222676) (lf 137449758998542) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 49483795300435) (lf 9076743917160580661260) (lf 49483795300435) (lf 49483795300435)) (node (lf 68177774944340) (lf 1126010965704917030) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 1253401) (lf 8043555121041219354652) (lf 1253401) (lf 1253401)) (node (lf 67623924883483) (lf 1056806) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901717) (lf 137447141605390) (lf 8120901717) (lf 8120901717)) (node (lf 9372081034555501134010) (lf 111062620389426) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 270353) (lf 9297996769550045495326) (lf 270353) (lf 270353)) (node (lf 17114325151) (lf 6979436552) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 107756703236118) (lf 14832853197) (lf 14832853197)) (node (lf 3440927) (lf 129756465823826) (lf 3440927) (lf 3440927))) (node (node (lf 130303739125925) (lf 8043708259921224646714) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 738667307118739468) (lf 59928551710789) (lf 59928551710789)) (node (lf 974887) (lf 8707773014585280905242) (lf 974887) (lf 974887)) (lf 3506557))) (node (node (node (lf 94568470151309) (lf 7379454317788934766616) (lf 94568470151309) (lf 94568470151309)) (node (lf 9002857884217955877012) (lf 1098966829697499156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 81370839941134) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 16375513126) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 9297996768450533867548) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 1107978977626996778) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 945837291111497748) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 9224434984231558283314) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 125356406571173) (lf 6641602578033813061672) (lf 125356406571173) (lf 125356406571173)) (node (lf 1548449) (lf 84664945688584) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 1062957271447273494) (lf 8523604047) (lf 8523604047)) (node (lf 3375425) (lf 1126035154961088616) (lf 3375425) (lf 3375425))) (node (node (lf 26941189316623) (lf 88521021014024) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 81373255860236) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792233005) (lf 882795691481808932) (lf 68726792233005) (lf 68726792233005)) (lf 8855121781696298680336))) (node (node (node (lf 82208726765350394861289480) (lf 8855256894083166552088) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135252682408119) (lf 801729254693158938) (lf 135252682408119) (lf 135252682408119)) (node (lf 134704738771141) (lf 801734195516096526) (lf 134704738771141) (lf 134704738771141)) (node (lf 1117028513516011702) (lf 9076680883258471776298) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 33537051025421) (lf 7379454321087469649950) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107765) (lf 111057654333473) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139091) (lf 97866467393556) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153061708849987774) (lf 1098986069003403332) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12349415588) (lf 7600869300864496861228) (lf 12349415588) (lf 12349415588)) (node (lf 125358554284229) (lf 909820588183601160) (lf 125358554284229) (lf 125358554284229)) (node (lf 1056863) (lf 135247849914390) (lf 1056863) (lf 1056863)) (lf 3359055)) (node (node (lf 11879702697) (lf 88520081588236) (lf 11879702697) (lf 11879702697)) (node (lf 1695823) (lf 76972793577484) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 909817291662245924) (lf 139104127590573) (lf 139104127590573)) (lf 6715371526736136437776))) (node (node (node (lf 46182978256917) (lf 7822131141761518780444) (lf 46182978256917) (lf 46182978256917)) (node (lf 16711622837) (lf 909817295487451172) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003799) (lf 1126007667169984526) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727731871803) (lf 1125993373519118378) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 17044242358287) (lf 8043591150937750011934) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 1319016) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 9932963860) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457297) (lf 1098989367538286666) (lf 3457297) (lf 3457297))) (node (node (lf 1417261) (lf 8855419034664868462636) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 115455700910088) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 1098962979258679322) (lf 1777825) (lf 1777825)) (lf 3375473)) (node (node (lf 133603213615283) (lf 1125988426924900364) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436448785) (lf 801717706465624076) (lf 5436448785) (lf 5436448785)) (node (lf 140753663295664) (lf 945853783786012710) (lf 140753663295664) (lf 140753663295664)) (lf 7379517363785671557136)))) (node (node (node (node (lf 39585103085577) (lf 6420178589958019465240) (lf 39585103085577) (lf 39585103085577)) (node (lf 103915996995733) (lf 1157515274120101908) (lf 103915996995733) (lf 103915996995733)) (node (lf 120410953392339) (lf 1098955282677825548) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 1098993765584617510) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054252200188107210772) (lf 7600842270470639566876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399648939) (lf 135250735710246) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901657) (lf 16778215438) (lf 8120901657) (lf 8120901657)) (node (lf 9372076526007534436538) (lf 945853785262669874) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1319057) (lf 7822338308443889827870) (lf 1319057) (lf 1319057)) (node (lf 499769) (lf 882786895388639240) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 311318) (lf 16980353237) (lf 16980353237)) (node (lf 3424553) (lf 135254024044626) (lf 3424553) (lf 3424553))) (node (node (lf 130304007577741) (lf 9150566947541339553850) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1062926485121253388) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 1062934181703385114) (lf 66528037642313) (lf 66528037642313)) (lf 3408255))) (node (node (node (lf 918828892453732493) (lf 6641602569237720039448) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 31339772796951) (lf 93469293232150) (lf 31339772796951) (lf 31339772796951)) (node (lf 51132995510293) (lf 111055640641550) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440148023) (lf 1126034055449444390) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 49481915809819) (lf 8043699236229295472668) (lf 49481915809819) (lf 49481915809819)) (node (lf 7010609527555859234970) (lf 945853789087875122) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626206978075) (lf 1098959680723795988) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513900345000124) (lf 9076897060438632464434) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 29689901285415) (lf 9150395800859894513704) (lf 29689901285415) (lf 29689901285415)) (node (lf 2105505) (lf 90166933094408) (lf 2105505) (lf 2105505)) (node (lf 14967070927) (lf 111057654333462) (lf 14967070927) (lf 14967070927)) (node (lf 3506497) (lf 9076897092324469669996) (lf 3506497) (lf 3506497))) (node (node (lf 104465417232554) (lf 107762944606216) (lf 104465417232554) (lf 104465417232554)) (node (lf 130306155323589) (lf 945832893064855564) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 1062939679260983332) (lf 132507057873101) (lf 132507057873101)) (lf 6862891436130552741904))) (node (node (node (lf 114910844559501) (lf 7822338305145354944536) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825639465) (lf 945844442769276954) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 1062942977795899406) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445950943320) (lf 8707773023381373927466) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 85837127663781805736280076) (lf 6641602572536254922782) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 13557309514) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 8707745989688981749780) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056881) (lf 9003074065242245660740) (lf 1056881) (lf 1056881))) (node (node (lf 32438747504683) (lf 8855247897879028072492) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761481) (lf 1098971775351734280) (lf 1761481) (lf 1761481)) (node (lf 1056857) (lf 16509747222) (lf 1056857) (lf 1056857)) (lf 3539285)) (node (node (lf 11879686289) (lf 882782501436162060) (lf 11879686289) (lf 11879686289)) (node (lf 12322848423588720623630) (lf 1107962482066243596) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 9298240007368016167084) (lf 1098968476817358884) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 6715389541134645952528))) (node (node (node (lf 116558702772373) (lf 9150296715071022415900) (lf 116558702772373) (lf 116558702772373)) (node (lf 1531963) (lf 11007172644) (lf 1531963) (lf 1531963)) (node (lf 135804250415315) (lf 1098989367538040846) (lf 135804250415315) (lf 135804250415315)) (node (lf 69277487677498) (lf 135251339690026) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 52228882915343) (lf 8043600158137004769310) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 135250735710312) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 129752305074196) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 9076861044835752968266) (lf 3424537) (lf 3424537))) (node (node (lf 33538124898317) (lf 8043618181331607306286) (lf 33538124898317) (lf 33538124898317)) (node (lf 6040436811) (lf 129749620686856) (lf 6040436811) (lf 6040436811)) (node (lf 1990885) (lf 8707628899397204787226) (lf 1990885) (lf 1990885)) (lf 3539313)) (node (node (lf 133053122248883) (lf 90170758299662) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448525) (lf 9224173754562449391628) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 1107983372787269670) (lf 16443662547) (lf 16443662547)) (lf 7527172381168909221904)))) (node (node (node (node (lf 42333143965709) (lf 7600770210677578252312) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716973625493) (lf 1157518572655034388) (lf 101716973625493) (lf 101716973625493)) (node (lf 133055538430163) (lf 134149814779916) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905641074869) (lf 852006) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 101165808427156) (lf 6863008536317934354460) (lf 101165808427156) (lf 101165808427156)) (node (lf 138001394393259) (lf 909820594022334506) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384921) (lf 9932292116) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658419804) (lf 9076743938051301589042) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3489988645) (lf 8043735266125826129950) (lf 3489988645) (lf 3489988645)) (node (lf 1056817) (lf 9932275720) (lf 1056817) (lf 1056817)) (node (lf 1826911) (lf 909820588183601174) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 1099008059235991656) (lf 3522861) (lf 3522861))) (node (node (lf 6936768500368374268044) (lf 88520619204628) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59929625468941) (lf 1125976880843964428) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726091) (lf 1125984577426096154) (lf 15906726091) (lf 15906726091)) (lf 5756068777307456864272))) (node (node (node (lf 43433863667727) (lf 8043555118842196099096) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258007) (lf 10805379094) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400518164) (lf 10334978062) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905775538359) (lf 8707664936990316838954) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 119857371906203) (lf 8855419025868775440412) (lf 119857371906203) (lf 119857371906203)) (node (lf 9224218816401005428890) (lf 1125997774183022642) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909840411) (lf 7453250299084138692628) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243728991) (lf 111063828348996) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 22542605918217) (lf 9150404808059149271080) (lf 22542605918217) (lf 22542605918217)) (node (lf 5100863557) (lf 6979633160) (lf 5100863557) (lf 5100863557)) (node (lf 17114587351) (lf 1126010965704917014) (lf 17114587351) (lf 17114587351)) (node (lf 3408201) (lf 9224480056511715786868) (lf 3408201) (lf 3408201))) (node (node (lf 12752126127) (lf 129753177489416) (lf 12752126127) (lf 12752126127)) (node (lf 130305886822541) (lf 6272586616372495335436) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 6567806592340562624548) (lf 130307900154029) (lf 130307900154029)) (lf 6198817656675055681552))) (node (node (node (lf 1220629) (lf 6198817663272125448220) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 1062938033081122842) (lf 8120639529) (lf 8120639529)) (node (lf 9003002018649834406036) (lf 11945787406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775554777) (lf 945849387216158762) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121506572230805) (lf 6641611579735509680158) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685058221) (lf 1062964971585765458) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 909808495569223700) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105585) (lf 9224471022924181962820) (lf 2105585) (lf 2105585))) (node (node (lf 3892690987) (lf 7527109346167288709164) (lf 3892690987) (lf 3892690987)) (node (lf 48933166948361) (lf 107759119400968) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827037) (lf 90170288537626) (lf 1827037) (lf 1827037)) (lf 3391835)) (node (node (lf 16174686353) (lf 945832896219463692) (lf 16174686353) (lf 16174686353)) (node (lf 122059751022794) (lf 7748398199865981878284) (lf 122059751022794) (lf 122059751022794)) (node (lf 9298240007367613317292) (lf 882798990016725030) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 7822194185559232315408))) (node (node (node (lf 30238650343447) (lf 6715371533333206204444) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576115755) (lf 97867339808806) (lf 34638576115755) (lf 34638576115755)) (node (lf 16577716439) (lf 1062964968028782606) (lf 16577716439) (lf 16577716439)) (node (lf 139105067229403) (lf 882803390479368242) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 86441664369572614550765582) (lf 7379535385880762466334) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325103) (lf 16375881844) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 137448886583316) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 9076897073632771997770) (lf 3375389) (lf 3375389))) (node (node (lf 59927477723149) (lf 8043618184630142189620) (lf 59927477723149) (lf 59927477723149)) (node (lf 1053962173398221003) (lf 137447141605384) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15906676933) (lf 8707664928194223816730) (lf 15906676933) (lf 15906676933)) (lf 3473785)) (node (node (lf 64325255864371) (lf 107762944606222) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432137) (lf 909804097522712588) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 13153894438) (lf 16577880243) (lf 16577880243)) (lf 9298239956233342550032)))) (node (node (node (node (lf 41784394776589) (lf 9371657641756916432920) (lf 41784394776589) (lf 41784394776589)) (node (lf 6936804533563976614036) (lf 945844442366623764) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610195) (lf 9224470992137856385036) (lf 64327403610195) (lf 64327403610195)) (node (lf 9298276040563618513108) (lf 15838576678) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 7822257242551085383708) (lf 1269787) (lf 1269787)) (node (lf 138001528610995) (lf 1062942981353209898) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711885001) (lf 738671709728833556) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792886373586534460) (lf 1125997771565629490) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 98967590600869) (lf 9150566932148176764958) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564849) (lf 93461307113480) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 97863514603542) (lf 6376087583) (lf 6376087583)) (node (lf 3473717) (lf 16509747304) (lf 3473717) (lf 3473717))) (node (node (lf 8707709974640019669132) (lf 88520081375240) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 7231790286609372577804) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 134150754304026) (lf 15772246187) (lf 15772246187)) (lf 6715299469142098378768))) (node (node (node (lf 1187857) (lf 7896017195049270280216) (lf 1187857) (lf 1187857)) (node (lf 135802505322675) (lf 137449758998550) (lf 135802505322675) (lf 135802505322675)) (node (lf 121510330785941) (lf 1062939679260966926) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204310421719) (lf 882798992432857130) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1286173) (lf 6346436652957855711262) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 1062957275004371012) (lf 4094124077) (lf 4094124077)) (node (lf 67626072629275) (lf 7231925398996240449556) (lf 67626072629275) (lf 67626072629275)) (node (lf 14093889002893308837950) (lf 115461874925636) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 89464347826477860678565896) (lf 6715425585324827770924) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 125907840344261) (lf 135247849373704) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 1126015363751493654) (lf 17114587295) (lf 17114587295)) (lf 3391821)) (node (node (lf 3288670225) (lf 88520081457164) (lf 3288670225) (lf 3288670225)) (node (lf 8707800064226900869260) (lf 9002749775282748817420) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 93469494558756) (lf 139104396091597) (lf 139104396091597)) (lf 6715326490739862650896))) (node (node (node (lf 46732801187861) (lf 6715326497336932417564) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639129) (lf 1125988427864424474) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 1062957271447273486) (lf 1761367) (lf 1761367)) (node (lf 1153058410180837560) (lf 1062942977796407338) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 8117414157133615939732) (lf 6715425577628246376478) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091053) (lf 1126015363751493665) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855771) (lf 945837292588253204) (lf 138003407855771) (lf 138003407855771)) (node (lf 3547567) (lf 9002956974950468698186) (lf 3547567) (lf 3547567))) (node (node (lf 102266259734699) (lf 8043681230626878980140) (lf 102266259734699) (lf 102266259734699)) (node (lf 12101532535098593320968) (lf 111057654333448) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1810649) (lf 945840589646381082) (lf 1810649) (lf 1810649)) (lf 3473761)) (node (node (lf 3892740147) (lf 10805673996) (lf 3892740147) (lf 3892740147)) (node (lf 7583965263) (lf 9224137725765430362124) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279994892218925104) (lf 11408850982) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 9150359758868735950864))) (node (node (node (lf 29688827412503) (lf 6641602571436743295004) (lf 29688827412503) (lf 29688827412503)) (node (lf 67624193450011) (lf 10805379110) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401673) (lf 129749620686862) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 9224254840246463135794) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1318945) (lf 7896044219945569435678) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 16778535034) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 10334978070) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 14093713490) (lf 3490077) (lf 3490077))) (node (node (lf 97318390292621) (lf 8855401025763917086774) (lf 97318390292621) (lf 97318390292621)) (node (lf 128657491869899) (lf 16509747208) (lf 128657491869899) (lf 128657491869899)) (node (lf 15369543845) (lf 882790196339834906) (lf 15369543845) (lf 15369543845)) (lf 3391869)) (node (node (lf 64324987412517) (lf 129753177489422) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 9224281840953506480140) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 945866977925742630) (lf 2007157) (lf 2007157)) (lf 6420169582758764707864))))) (node (node (node (node (node (lf 40134926082057) (lf 9371648634557661675544) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716973740197) (lf 725164212334313492) (lf 101716973740197) (lf 101716973740197)) (node (lf 5772050515) (lf 9224317869750525509644) (lf 5772050515) (lf 5772050515)) (node (lf 68177774944308) (lf 115455700910118) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 13745439023113) (lf 9297933718055750565916) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 2105382) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385241) (lf 15838576654) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501002938) (lf 9002920932959310135346) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1319071) (lf 9371783745845017919518) (lf 1319071) (lf 1319071)) (node (lf 516157) (lf 114696) (lf 516157) (lf 516157)) (node (lf 16980353243) (lf 115454224154646) (lf 16980353243) (lf 16980353243)) (node (lf 3473695) (lf 9003074072938827055186) (lf 3473695) (lf 3473695))) (node (node (lf 103915460059277) (lf 8043735281518988918842) (lf 103915460059277) (lf 103915460059277)) (node (lf 42336231399437) (lf 765688905285615628) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121098345) (lf 111061009776666) (lf 8121098345) (lf 8121098345)) (lf 3539325))) (node (node (node (lf 112160656195725) (lf 7527028270378879615000) (lf 112160656195725) (lf 112160656195725)) (node (lf 9002857885867424645268) (lf 1107974028952256532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610181) (lf 9932275726) (lf 64327403610181) (lf 64327403610181)) (node (lf 8523817079) (lf 16509747238) (lf 8523817079) (lf 8523817079))) (node (node (lf 31887850700827) (lf 9371783744745506291740) (lf 31887850700827) (lf 31887850700827)) (node (lf 138001260109995) (lf 1125993376136511530) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626206978131) (lf 81370840088596) (lf 67626206978131) (lf 67626206978131)) (node (lf 139104664527037) (lf 134152364916786) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3154452519) (lf 6715425583125804515368) (lf 3154452519) (lf 3154452519)) (node (lf 1515697) (lf 1125984577425457160) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 13153894422) (lf 6375989279) (lf 6375989279)) (node (lf 3408193) (lf 134156257230956) (lf 3408193) (lf 3408193))) (node (node (lf 25841409253391) (lf 90170758299656) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629963) (lf 9002677717688710758412) (lf 130306960629963) (lf 130306960629963)) (node (lf 68177238007852) (lf 909817289648685092) (lf 68177238007852) (lf 68177238007852)) (lf 9297843639466133225488))) (node (node (node (lf 82209907429036952849072140) (lf 9150404799263056248856) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 882794047985975322) (lf 3825655849) (lf 3825655849)) (node (lf 119311307415701) (lf 909820588183601166) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144050111280234678) (lf 9224254835848416624682) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 51129237069837) (lf 7895963155152276619294) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094009373) (lf 111061479784522) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439131) (lf 9002812830075578630164) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 1107993268392362052) (lf 1056895) (lf 1056895))) (node (node (lf 12349472937) (lf 7822230229749414133804) (lf 12349472937) (lf 12349472937)) (node (lf 125358554316997) (lf 945849385739436040) (lf 125358554316997) (lf 125358554316997)) (node (lf 761945) (lf 137447141605398) (lf 761945) (lf 761945)) (lf 3457359)) (node (node (lf 11879702673) (lf 765700456734605324) (lf 11879702673) (lf 11879702673)) (node (lf 44535523139599) (lf 1062926485121449996) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307497500845) (lf 111061680865316) (lf 130307497500845) (lf 130307497500845)) (lf 7527028265980833103888))) (node (node (node (lf 117110136316053) (lf 7895918118056491204636) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416524441) (lf 945846092506480676) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822162) (lf 111057654333454) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827243499579) (lf 129753781469226) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696870935) (lf 6863008537417445982238) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 2105448) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 1098959680724336660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490065) (lf 1107996566927245386) (lf 3490065) (lf 3490065))) (node (node (lf 26941055131661) (lf 9298140892434703007788) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 1062964968028782600) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 1107970178647638042) (lf 1712289) (lf 1712289)) (lf 3457393)) (node (node (lf 133603213631667) (lf 88520618311694) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965257) (lf 97865930522636) (lf 7583965257) (lf 7583965257)) (node (lf 1153054011597390000) (lf 97863514603558) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 8043600150440423374864)))) (node (node (node (node (lf 39585103151113) (lf 6641539518842936737816) (lf 39585103151113) (lf 39585103151113)) (node (lf 99517816152213) (lf 88520618459156) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089990970954121427) (lf 1125976880844701708) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028053) (lf 1108000964973576230) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252200188107210760) (lf 8043564128240474112028) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103916399648923) (lf 137449758998566) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384981) (lf 1108019656671526926) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 8707809056576439468082) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 8043699237328807100446) (lf 1351717) (lf 1351717)) (node (lf 499761) (lf 909808493555515400) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 134148203528214) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 137453047332946) (lf 3457321) (lf 3457321))) (node (node (lf 103915460010125) (lf 9298140900131284402234) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625468997) (lf 9395355660) (lf 59929625468997) (lf 59929625468997)) (node (lf 66528037642281) (lf 10335617050) (lf 66528037642281) (lf 66528037642281)) (lf 3473791))) (node (node (node (lf 25840603766799) (lf 6862963498122637312024) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638307680295) (lf 97867339808790) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 6979502094) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 1126035154961088550) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120409073885339) (lf 8043708243428550230044) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227824150620029098) (lf 97867340251186) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905995) (lf 1107966880112754708) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445872513899808129212) (lf 9224471013028577312818) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1384489) (lf 7379517376979811090472) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 97859890626568) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587355) (lf 1062960569982205974) (lf 17114587355) (lf 17114587355)) (node (lf 3522881) (lf 135256305746036) (lf 3522881) (lf 3522881))) (node (node (lf 104465417232554) (lf 111061479538696) (lf 104465417232554) (lf 104465417232554)) (node (lf 114912724033677) (lf 1062926485121318924) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057873069) (lf 11006165028) (lf 132507057873069) (lf 132507057873069)) (lf 7600761199080276983824))) (node (node (node (lf 96767761850508) (lf 8855355973274968883224) (lf 96767761850508) (lf 96767761850508)) (node (lf 3825639449) (lf 1157540563290570778) (lf 3825639449) (lf 3825639449)) (node (lf 134704470204565) (lf 11408850958) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950812216) (lf 111062083518506) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 6862963501421172195358) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 1098989370558283850) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356819) (lf 107762072190996) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105599) (lf 134153572876356) (lf 2105599) (lf 2105599))) (node (node (lf 31888924573739) (lf 9150395803058917769260) (lf 31888924573739) (lf 31888924573739)) (node (lf 1761487) (lf 97863514603528) (lf 1761487) (lf 1761487)) (node (lf 729121) (lf 16778215446) (lf 729121) (lf 729121)) (lf 3359063)) (node (node (lf 16174686381) (lf 909815644810723340) (lf 16174686381) (lf 16174686381)) (node (lf 1504253957957607438) (lf 1125976880844161036) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 8855504637150434525356) (lf 135250937036836) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 6862963493724590800912))) (node (node (node (lf 116560313385109) (lf 9297870667660967264284) (lf 116560313385109) (lf 116560313385109)) (node (lf 33539064487963) (lf 1125990077601628196) (lf 33539064487963) (lf 33539064487963)) (node (lf 16577667287) (lf 1107996566926999566) (lf 16577667287) (lf 16577667287)) (node (lf 140204713140467) (lf 137450362978346) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 52231030431771) (lf 8855256897381701435422) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 137449758998632) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 9003074038853966594068) (lf 6241869909) (lf 6241869909)) (node (lf 3473689) (lf 134153975529546) (lf 3473689) (lf 3473689))) (node (node (lf 59926403964941) (lf 8043708253324154880046) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416455883) (lf 851976) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990891) (lf 93468823470106) (lf 1990891) (lf 1990891)) (lf 3408249)) (node (node (lf 133053390684339) (lf 10804838414) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027448521) (lf 882782499758440460) (lf 14027448521) (lf 14027448521)) (node (lf 16443662515) (lf 945863679390810150) (lf 16443662515) (lf 16443662515)) (lf 7600977371862391160848)))) (node (node (node (node (lf 42334217707533) (lf 7895918115857467949080) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702591025301) (lf 801729254290505748) (lf 134702591025301) (lf 134702591025301)) (node (lf 133055538446547) (lf 135249326424076) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104664461525) (lf 134148204068902) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118757994471572) (lf 8043600157037493141532) (lf 118757994471572) (lf 118757994471572)) (node (lf 138001394393243) (lf 909820591874850858) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368585) (lf 1107966880112623636) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419772) (lf 1062947375842918450) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3490021413) (lf 8043744273325080887326) (lf 3490021413) (lf 3490021413)) (node (lf 96718788214909369626001440) (lf 1098959680723648520) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 945849385739436054) (lf 6376087639) (lf 6376087639)) (node (lf 3457327) (lf 1108015258624950376) (lf 3457327) (lf 3457327))) (node (node (lf 8707709976289488486564) (lf 93469293944874) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 6051198665889813790732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 129752707727386) (lf 15906726059) (lf 15906726059)) (lf 5829855753602429288464))) (node (node (node (lf 25290780835855) (lf 7600842268271616311320) (lf 25290780835855) (lf 25290780835855)) (node (lf 65424633159703) (lf 17247830038) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 90162503909390) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204444672215) (lf 97867943788586) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983952629915) (lf 9150566931048665137180) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227823600260169882) (lf 909834887673495620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072694859) (lf 7748398204264028389396) (lf 67626072694859) (lf 67626072694859)) (node (lf 14093889002893577470014) (lf 9224281871739832057924) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 57727112241189) (lf 8043618178033072422952) (lf 57727112241189) (lf 57727112241189)) (node (lf 5637734469) (lf 129749620146184) (lf 5637734469) (lf 5637734469)) (node (lf 14967038111) (lf 115455700910102) (lf 14967038111) (lf 14967038111)) (lf 3424585)) (node (node (lf 12752117930) (lf 1318920) (lf 12752117930) (lf 12752117930)) (node (lf 130306960629901) (lf 6567734521552385032204) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091621) (lf 7231889378995314442276) (lf 139104396091621) (lf 139104396091621)) (lf 6346391609265000529936))) (node (node (node (lf 29139004497941) (lf 6346391615862070296604) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 10805788698) (lf 8120639513) (lf 8120639513)) (node (lf 9002984002601856041108) (lf 1107983372787269646) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775554745) (lf 8707809052178392956970) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386186381) (lf 6715398556030482104350) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685058205) (lf 14094180434) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356763) (lf 8707773011286746021908) (lf 138003676356763) (lf 138003676356763)) (node (lf 3449251) (lf 945866979402203210) (lf 3449251) (lf 3449251))) (node (node (lf 102816082665643) (lf 8043618180232095678508) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 13153894408) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827033) (lf 765696601867206682) (lf 1827033) (lf 1827033)) (lf 3375457)) (node (node (lf 1466419) (lf 1157540562351046668) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 765688909446594572) (lf 1712209) (lf 1712209)) (node (lf 13577380161132188991568) (lf 945849385739436070) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 7895981161854204739600))) (node (node (node (lf 47830836387863) (lf 6862945485923151052828) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576115739) (lf 107762944606246) (lf 34638576115739) (lf 34638576115739)) (node (lf 1108007568621101266) (lf 14093533198) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 139105067163867) (lf 8707746006181656166450) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 104464343359642) (lf 7527109338470707314718) (lf 104464343359642) (lf 104464343359642)) (node (lf 12819325087) (lf 16509747233) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 9076897043945958047764) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 9224471026222716846154) (lf 3391773) (lf 3391773))) (node (node (lf 90673421238059478307651596) (lf 8855355988668131672116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119860593524939) (lf 15838576648) (lf 119860593524939) (lf 119860593524939)) (node (lf 15906676901) (lf 97866870046746) (lf 15906676901) (lf 15906676901)) (lf 3506553)) (node (node (lf 33538661834789) (lf 111061479538702) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 8707773006888699510796) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 1098986069003108390) (lf 16846315731) (lf 16846315731)) (lf 9298275985030361579536)))) (node (node (node (node (lf 41784394874893) (lf 6346436649659320827928) (lf 41784394874893) (lf 41784394874893)) (node (lf 9002857885867424759972) (lf 88520618999828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045651) (lf 9224479999337111142412) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513076) (lf 1099008059235991590) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 32437673631771) (lf 8043618171436002656284) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911211163) (lf 11408850977) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 8707601874500905631764) (lf 14564270233) (lf 14564270233)) (node (lf 139105067245805) (lf 129754318340146) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026919682631073957) (lf 9298140884738121613342) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1564833) (lf 6979502088) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 11945787414) (lf 6376054863) (lf 6376054863)) (node (lf 3359031) (lf 16778215528) (lf 3359031) (lf 3359031))) (node (node (lf 8707709976289488437388) (lf 10804641800) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 7453151215494289850380) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 135250265948186) (lf 1941613) (lf 1941613)) (lf 7526956208386795044880))) (node (node (node (lf 9346855575561) (lf 7379517368183718068248) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465954169010) (lf 738678859909857306) (lf 104465954169010) (lf 104465954169010)) (node (lf 134704470319301) (lf 11006148622) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310192311) (lf 8707746001783609655338) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15944730714125) (lf 6420223629252828135454) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 13154656324) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357961242) (lf 7453286327881157722132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578889951) (lf 9224317900536851087428) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 101166882300068) (lf 6862999537914772619308) (lf 101166882300068) (lf 101166882300068)) (node (lf 125908377247941) (lf 137447141064712) (lf 125908377247941) (lf 125908377247941)) (node (lf 778333) (lf 129749620686870) (lf 778333) (lf 778333)) (lf 3457357)) (node (node (lf 7583703081) (lf 725164211797442572) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132620) (lf 801717702841647116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 801730900605157412) (lf 139104396091565) (lf 139104396091565)) (lf 6862900443329807499280))) (node (node (node (lf 28589181566997) (lf 6862900449926877265948) (lf 28589181566997) (lf 28589181566997)) (node (lf 16711622839) (lf 90170758316068) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254355) (lf 13153894414) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 11409358890) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 6862999530218191224862) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 1126015366369067090) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 8707809040083765051412) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375377) (lf 9224317903835385970762) (lf 3375377) (lf 3375377))) (node (node (lf 128654538801323) (lf 8855337969871575646252) (lf 128654538801323) (lf 128654538801323)) (node (lf 14027399365) (lf 13556596744) (lf 14027399365) (lf 14027399365)) (node (lf 1810641) (lf 84669374971930) (lf 1810641) (lf 1810641)) (lf 3490145)) (node (node (lf 3892756531) (lf 1098966829160628236) (lf 3892756531) (lf 3892756531)) (node (lf 5436465169) (lf 7231925394598193938444) (lf 5436465169) (lf 5436465169)) (node (lf 132507057660081) (lf 1107978974740693030) (lf 132507057660081) (lf 132507057660081)) (lf 6715398548333900709904))) (node (node (node (lf 47281013456919) (lf 6862963500321660567580) (lf 47281013456919) (lf 47281013456919)) (node (lf 32439015923739) (lf 129749620146209) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901719) (lf 851982) (lf 8120901719) (lf 8120901719)) (node (lf 138005018534075) (lf 7748542335944778924082) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 270367) (lf 8043618172535514284062) (lf 270367) (lf 270367)) (node (lf 17114325175) (lf 666609712007053320) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 765702099425329174) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 1098993765584797778) (lf 3522845) (lf 3522845))) (node (node (lf 130304007577771) (lf 9150548930943806783542) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 16778215432) (lf 1679437) (lf 1679437)) (node (lf 1099008066820014244) (lf 107762474844186) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3416479)) (node (node (lf 64324987412501) (lf 1318926) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 945832894541742092) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867093) (lf 111057654333478) (lf 68727597867093) (lf 68727597867093)) (lf 6862891440528599253016))))))
set_option maxRecDepth 524288 in
private def p28394 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32e08080ca8193040406440cf8202033a35cc6c70d711aee36386ba8d6f1b1c35b4045820a0112327c6cb0c9d1a5e3648696809704140254047820a011a2ebc6cd0bad177636685dc8123040c048408d82060232047c103011d1a6636486988d3b1b2434e46958d921a5234dc6c90d35176636685d88e471cc439147158e621c5237fc7310dfd1c263b087088e8f1da43a3473f8ed21cfa38bc7690e2d1d463b987508e971dcc3a547378ee61cda3aac77f0ea91cf63bf873c8ea71e2c3a945538ec6154a3adc75d0aa51d663ad85528eaf1d642a9472d8eae154a18bc72d062d1cae395831681e303fc07840f381fe03ca024c105009103d607f80f4a02714dc81046cf8d9e409a368c6d1203d400e086902884ab042c12a4fdd820a400a7ddc4f520253e3e3668fdc910f098444346d587ea3eea369c2611f1d013e086804e80a7043402940dd82120372028c10d00a1037e08480de81f7041c07d45e58daa17922f1c6d50bc5178636a85e0812f042c04b409982160262358c6d10d611976369865c8d8b1b3c362465b8da6196a32cc6d30cb103e608380f88d871b3c36146c18d9e1b02357c6d10d5d1ab636886ac8d571b4435546a98da21aa2812c10d20491d7e16d875e8e1b1dcc38650358b0238523b8c68f0d151cbe18b85530ee21cba392c725062d06de18b87310e5d06c60d8831d036d40ce2cb818902c140c601f80388fd323c401887e8a05f136c1be496792aa21fc00a87ce8fdf255c33189668fc31f843f780350f811f8e81787c3006a1f8a817c0310066236a816c0e50075401e080805904a60242379c09106ba401c379502b800606ec0098fec8c1b183430b8570a053073402850278a5e1b12812c3ff03aa014a811c3f50a0a15a22edc6cd0bb5408608580faa03f186c28686aca03b1b4413286110cb1038608480e0a03717d420b501985961a6a80bc57506854056248853307de15a21ccc33307c20e62809c101057e028c0655011890201dc046432d864a158419686790d5d403e082801509fe033a806c101058e004c067500b8bda110c20a46e584ae12342a986e50119095624a8098827b095409e5009874a009a803c7310e75401602c84fb1fbd1b9e3b086e6a00707041f58046a003136c1bd4fff82ca00aa7fcc44f06893d4e2bd8f529fcf14047f3869d13231e1437ec7610df922ee2f48570914f15e42b84871932222ec45380a510e126467fc8907014226427fec57b0ae6067a385c33b07851b7636e870a9ff715cc2e64ff98146027c4904ff7850a054a7fac10101221bac0654ff38afa0d1a7f8c57d06893fbe081850100ae3f9a387c7690e1d3f7e0818fde8ddb1dcc37647298e520c5a7f6c1030122012c7f5c6ed0ee61b8a38fc78b0e3d3fa63bb86f18ec21bc27f3c2cb019d3f962a986e58dda1dcc3ad46d98db21b92380c78b0e013f5e7eb874a9fc715d41a34fdf81221bac06747678af6048a37bc44f1fbd1ba636e86e88dd71bdc3bf86ea8bab1b643b345d18baa15ac2e847398ed21ce27f0c05508b53f7e2bc83469fbb07041f585dc8efb1dfc3be4fdb88661d043b74fd98bf615c27ebc7730f013f5636e86f29fa717ec0f84fd18bf20aa40f84fcf855202ca7e6c087001d3f2e25b84088b17162c19b4fc98d9e14e42b44fc789ea145c7d2488783963e82164c2c905820af444342c990fe0b244524fc5862e194436b87289f4b3e9406747498aa61d2421a4fc38aa63d943c487569f83113c0374fb59f6a138a7dfc57d02452036019803110193ef624b84549f6f14b45068fb69f770cec28583ba8bcf1b542f34a0d8a0614141a34a0b941a282c1974837902a00bc41b47278e4e0c5a7dcc18f02493ede1f783610ad13ed620884130bee139a7d9c58317dd3e767ce83169f6308c46574faf8bea07ba7d6c23f03de17d41224fab8be219027d4c28103bd3e9e23f8fa48ee31b743b146d78dae1dc27d2c5530dee1dfc3ac4fa39f120322388c77f0e213e8608c813e8ebf0424289802301bd1d263ac87418efe1d2236dc6db0ebe154a2d2c2c909fa16940bc83990e261d843a04f9f862e3d947cec7250f131e2c3c447198efe1c627cdc2831c613e662c985d29f2f164c2e74f958afa04924e1c9c313820cba38dc7730e353e4e2f885709f2317ac7ba4f8f82320b5410f4f7f8b263dfa04ac10b012903de08380f69f1b0cec1b14f8b8b2615c27c4c6fd062e1b6c3964a11941e28441974f87820e042c4044a7394e229cc1974f8380d63e0c0384f8584ce3e0a19ec33d0ae13e0e24d8f7a9f03083c0354a15942628541974f7f8aea15c27bec5f90ae1026e085849f01353dee085809a9ef3041c17b80f69eef06840b14f758b3615c27b9c59d0ae13dc61658f629edf17e42cc857d0ae13db62ce837c9ed717cc7b54f698b363da27b5c473082d1c863c587209ed30a9c0b14f6786fe0daa35ec6c70a4a1af27b2c6c70d793d8e3648501062e033c3938f618efe1bda7afc6c90d9a169a7aec5f3082d3d6e0c180249eb315ec2b84f578bea15c27aac5f503d91d3e3c5874e8e8b1d943c587449ea7086c0924f5188e619127a7c1a702a93d3607280ac9e9717dc2b84f49884210227a3c3a5068d3d1605f80aa9e8702fc0324f418466077a79fc1fd03b93cf622080709e770e141b54f3982e60e2c79bc0bf003d) (q (ReplayFast.packedGroup 6 0x3de62fd91bf1ef207c28dfc5fb05fa45ac07c8531082d46f625d8408a3771424272418b8316063c15a51b985fe14d431f86c48da30b6436851b78d3e1a127c9c5991f2546d620c806ca3670ff402951b18756064401451af830605828d6c3050a7a03e28d5c2ff0d8546960c191a4a35306142bb85cea34f15ec45d51a582be058489a9184a347167418182f902c5468624e84991fe1467e2ce82fb05e6058a8cec6870d1a17ac358519b8afa16748bf8125024205841669188a33316748cbc3790afa3fcc1bd8343092e14b428183ef056d432e29590caa32b06142bb85d2a30b060c87a917d230a04928c9c6910c15464625b836ca31f2b9c34c518d8342057a8c3c16102be0484092917f059a461a8c2c2cd2309462e15580b8a31316748b3815f230f0bd48c2c1c50569460e28980e0a303143c070517f824a0984090517d830643d41308124801b00fc00643c187f617921dec3c10abe0ef28bdc5390d8545e629c86c4a2ef136481b517582c60b3c0af50cb89223eda31ac5970ae1097e12f90cb0cba18d48714295852a05828b9c505077545c60c48028a2df0e841b082b6a2db096c8b2516b85fa45a629b80faa2cf16740b0516583960b3c15a516384b60ad28b0c42f066d457e52080bf141d457605f89a0a2b7041c08482a501653e06084810b1f01456615780b290a30424085806c902f0434083810b10a21e840188816a2af17ec20951558a221ab28a9c3f1039217928a8c48f229f14cc15b514d8bf207ba8a5c38506d1452617b8531016203e28a3c2db01b945162cc837aa287097c32e50898c76422285ec48f081a11da2a7c5470a9a153c33182e721794506134865c8e2314043be8f610e221a6c066828502ed44fe12886010c9d44f629a82ff0c7e1b0289dc3a3219907560ea80508dd71bac0464873904224a402c8872a27313641bd5137876a0d0a89ac15f05ea0582899c5050a161052857c02b004e07340295071887a408e038806d04c63dea543ca87215d0a5e5438296a02b2a1c83844cf950e133a7dbca87204515a65439014865f2a1c7db42b7950e15a215aca87065d089615a8319056d088e1128321044544c60bf815ea25f0f141be512da216247a895c0a1114944a61a58342a24f17ec20b512582de0542891c5f71ee944862f88f74915b22b4487809f1305447e26e80b4a20f441c44048d390ae234c05188cea23b1034271511b8b360aac0b0511981121cba3bac5d50ee9445e2fd81eea22b0a140aa5113918224cc03b8822a22308c40ed510f88820d1a886c147024143662cd90d8a217263c04f88b8a21305ac81e510781422342882c4b90811440e36b8758a2030d4c19b50ff88420cda87ec0d1005543ee0f98fa2a1f323f447380791021241e3308906a1ef0e941bc50f583060482879c6250d711b7607886dd0aa543c608c8196a1df059483550ed84020452875c5e921c543a61559032a1cf165c86f50e582ca044a871c5730ae143862cb818902bd437e2bb8570a1bb05940a94ae78efa1d5a543ca8715cd436e25b840a950f160c54350d98556058a86bc36f09c12116422807711dd43561528162a1a7108419c50d183c204923c7c5d50f1d433e2ca83ab06f143362ca8378a197097c32d50c98a06139a863c5f9216d431616d819aa187125c2478350a18315e422290bf86c20d1251bc5f709ba105251aca37146a0cba85ec69921771df439350b988ca101a843c38506720dac20c9086a16f083c0f750b58832104a859c4dd206d42c60e5819aa15f0b540e1832e93af275c4e9832e949f293c526832ea15b108430550ab8466076a854c3f70bcd429e2108caca14b0e2c1c28bc0a147073c2f350a1845207aa7cecf9d0d7541261ab9048a13f0594827509d82ca0484092909b84c2051a84cc419212f1294204509587f2400a849c42f211942460b7801ca11f0dfc1a3508d870a0ce2845c68b0d0a0bfc367508984be1962843c4a50829421611a81de9ecf12947b35083894a1054840c419067141fe2bc843f068d133e26284cf0ad141f62c2907b8b0237c283cc579068541de21f8412a06f17dc20b429781a2401c05a806d00e20a5c1518107206d41d60f981daa0e70aa48035071816a042406c8568a0df1064204506d82d6054a344c2570e5d1a1e344856f0d0d41ae09a8112a0d32f148238b00a0cf1c2418b50658e8e1d6a831c37f08320d1a830c4a506d5417e0b58116a0bb069c0a8505b810e020282cc73906b9415e0ff81daa0ab0fe4029505384320492828c66f0ae1413e1368152a09b0ecc1a3504b85fa03ea824c3850669411e0b5903ea08b084c8085043870a41062118338a07f04ec089503d82a6045c1368fa4a07710942035039807e007281bc263065d40ae2f588a6a05307ec08b502784fe40860ee815303e60594092501f8842101a80cc6db0f211c5e1089010835706ac38b872aa02317e415481ee9eb317ac7ac500781a202e2802c38b06d13f9e07180ba9f8f12e42054fa583e607ba7d1c0d100e13dc62ea875a8de7122c3794f6382023e9241bc1011f4520360808fc68f170fa481546e582061b923bfc1011fcd1dce0808f628ed3121c8024763901a20da3b0c1011ee11d76243900689ef040c808439989ee0e62398c6c92031194e36586528ca31b2c328464d8d961932066c1010199) (ReplayFast.packedGroup 6 0x93c476891d11ca419c48d83eb0c7221c491886250c76245c29086b90f221b6c85192338c221ac2918c5650652196a80dc5d5238d18e62ad831f0c721b12143c239013e041c084828705c60b9c46d8871116f406c2ad832b063e22da80dc329064a158419586af0d6219c480d48b78d8a1b0c0d785f10b361a2a143c239013e043408387c30ace0cac14381c111710a1e11c809f132a041c15f87ef0aca03f40db8787116e2394143891d228217f430890a3245f1a6448f42878472027c08388b711ca406408687c301fa265415f87290dda0c5c373922d20ce246c37e87250e4206dc3a68787064a158414386b10bfa186c48a84fb0da522de07e8239013e265415f87290dda406402b88b701211b4e02c900f066a10d2143c239057e027c3f7810702120c9419590a3123e1cc434c86010b4617f447288d30da604640eb819702960a1a916c00307d2483e04891cf817e012a4cac1070d9a2426833891a916f041c11c809f0ace0cac45b86cd1173179c48d48b78472041c04f9019021a1f0c001890900ae07cc15f856501fa04242b383170dfa403c45688b71f1a245245bd00f0212042c20c84fb00e64034067903913cd08e680c8329021a041c07e8109064a1584195810b10d21ecc172823911721ac42fe88b70c22183c449807311620aec127805b090e2654579887920ce22d40e087290e360814087814895e700040de91cf012122de2b08325021208e445c86af0d6217ac083886905ca40642b3832b116e179c45a8af30ce2483c15d88930c3215c2907c109021a1ecc0e0848d04ae1b2c2fe80fd036e1de42c38652a0373d640a04af3821204343d9832b0ace08e445c9019116e095c2f388b503821b2c2b083250d5e1ac42f5810710d20b943f780fd0d1a21c42cd8529154209c40db87930d6f189c35c4239820e042443482e520320b0411c88b70d1e095c24686b70d0e1b24084810d0f66156c07e856706560c7c2f388b5038206dc3bc8af30ca218943624af382120cac2b385e70b0e22d235bc6c9021204343d9810710d21fbc2ad80fd0ace0cac18f86b70d8221c429485e7116a07047ce46b78c4a1fbc57986c9021204343d98565020e03f42b385610656179c57788b5038216342c785a10b4606dc4548879115a22143c987790d6e193c907913f10e217f445888930da60cec2288a2d8bea07c431f901a84730b043648107021221a4172810d0f6640643f78565065203f42b3832b047221c42f3865b0cba22d431285fd03821adc3c687930efa06dc34c824f09f2224c38fc615116108e62ad831f0d8a0b04364868f020e042443482e5021a1ecc80c87ef01fa159c19586250c6218e444b8075049228f434585e70b3622d451681c104fe1c9438f82388fdf156c18f865f0d861fba915c10d020e1efc0e089009147041c08489030142228a895c107021244aa408c1070212042c3ff80a1102148a67ee80bf0119489e45b809f1239428e04f8501123d406608381090216206404f880493131b2c12b848d220619423f7c561064a197c357810d020e04242b38871244619843f58989037607043f790a313152626084889f0ac20c9432f86af131e1404165810711fe14a417886c701fa159c1958989036e1e4c7b28625203248962f3898aa03303f4085884b021a1fac2b2832907d61cbc246865b1319262608388ff0a520bc4085884b021a1fac3638565065203f41248257049e25e44c6897520ce262c1f5865b2412189431d89871eca262423d9018a0cf159c19585e681eb01d4124906701e9488e08381090cce198c8964661820e0424330912ba2562412910c10d02120c941958027033d487e52489bf0716295290ec3a521ee0dec1978342a437096412252198386067a8a3c509228d485e14781eea42b05a4089521384c6019c908c49b0131483e24285ff0c9d483623e851f0aa5482e2ce8378a307008c8c1520984ca185432e444b89361142222c44508960ada903c3a306f548162f885930d19480e1bd83ed06f948062c985eb0d3e1a2a8ffd013092a0c6c04c51fd8a0a0efa8fdc3f10bc947e62f690dea21f15f488751f780ca028c0ee5163854a083c0f481ef0ade15b486a81610246070c17d818122c547d620c8070a3e70a948b351f1a05e136c2b78416a3df07bc12c81f0a3db0e941bb51eb83f6045c0ee91e982ca09b40b0516d8b2e15dc8c3515185e604948b68766a2670fb42fb91330bee40dc8a88414a3cf108c204423d853a08f40f851e5a27614b41bd51e38bd615cc7ba42a18b3a0c6415091a323394786546858315d9477e2b38561077247428eec2ab016525f60b98112923308443b34853820e042c4be891900ea214a488c46508152056083810b102a01e448851db86560c7c0da51d98212041c192831f22b1475e11889c4a3ab09b405951d3821a042401251d1821a042401349cb86520c94195831f13ae108c4e551cf8dda1ca2375c30706121bac067492f85961a62462c5ef03d92096083810b118a01d4412483f883207cc03947e5821a042c497883f00021f928e6c5f905221a128e5c19102494476281852b22390676059850901c106660cc832303394726193832104b2048c08e85770335471e0e083eb0bb53fae12b848d011e3fac02451c587020e0c3ac51c384b607140a351c184ae193a8dfc53d01f5))) (q (q (ReplayFast.packedGroup 6 0x18e443644818212041c08587f909021234433870d10d918662b083250d621bc22a7c617021204f411c80a5021a041c05187a920ce21ac1f581c10d9a042c3fc87ef01fa17f430c886f09e60b0434c87850db6121c240848d10ca219c43686150e1a216c438824f0a9d186630b8109027a08e4052810d020e028c3d4906710d60fac0e086cd02161fe407e83250ac21abc2f586d30c22186c30c886d10ca15c47ba8257091a13bc33886db10e20b9c18b827115411b4e30b8109027a08e4052810d020e028c3d4906710d60704366810b0ff21fbc07e885b0576093c369887105ce3e72369c109020e216c2b083250d5e042c3fc86710c1a2194039805b1445185e09e8239014a042408380a302161fe42ad83250ac20c7c28b851b096a12cc43388710d8a1b0c31f863d0e1621742cc85710d161ac430b861910ca216c03981eb00b6076450b4239821a041c2b3832b04721efc43b85670656179c09e88110da6228c24680fd020e042411c885f09ea1c3c3b988710a361b6c3b5810d0f7e24048e38107047204f436988a30b0e24023b9c13d10221b4c4518107021208e442f84f50ab603f42b3832b063e1dcc2f386c5120218942c3898891133f54374920e8ee704f436988a3020e042411c885f09ea204428b84b5096623f424681070212217c2ad83250ac20c7c36286c30c4a18f438585990d1615c435886190bfa185c46f91c111f6015c7ed470b88e62b0a369c70f020e08e409e810911121c2c36985170a3623f438688708e1f041c11c856706561b34387470b820e08e4084885f027a20442b28329090e120424588fb11fa23d4386887120ce48ac385865b0cba482431d860f11be239c89582c500ae093c17587728e17041c08687bf0212217c2b385610022005438588f69113041c08687bf0ace0cac43bc3eb0e1d1b4e09e8107021208e442f84f501fa159c19586db0eae154c3c28f610e821ba47ea86d30e1f179c48046d3827a041c084823910be13d408687bf10221fbc2b2832903821b4c2fe865c8da7041c08687bf0212217c1928561125e2414358860f0c2223ec46f824f058648b43694239827a2044086810701fa042419285610216028428e87ad047221c4363906711420fac38786af0d6246742fe859910ee228c3078611113a224403984ef090e016c3ab8a1b0e8212e42194877821204f4050906711421474083823910e21b1c08687ad07d61584192870f0d6217f4357919d0b32204412b848d0b0e03f456386530956440a387c2390de31fbc327c68715f908e6084813d0142159c19582390bce228211cc13d0142156c084831f0d8a1b0c31285f10e1e228c11c84f3114a19c43784239827a20442468257021a042405087ad07d6070436682390a3a03f419285610656262439786db0b1e1ddc43b864f0bfa1ac4895868b05920b142cd90f111211c3e08480a1102218e444a807514711bc608483250ac213cc27788a5113a18343584239821a042409e80a10f5a2044083830b05e203ac07382ed05d221c4444889520ce18e445088a307d63fac00088b710ed04f609e856706564894085813d109608e44c6848d04ae1c3c084889f021a1fac08388ff01fa0c942b0832b03820fac3ae910b0d5e1ac42f586f101860b0c16380c1018a25d44ab8fed0c32000449b81191eea065a378c10b109604343f5810711fe03ac07382ed05d23fac4b68979018f00048e18936818724241f581c10e5e0c5c06180c70dce1bc47ee80e5011924260e089088ebb0704246825705961d74484c0ef01da03a418b86e70de248a23aec2cb0a020fac0e0848d04ae1cbc2a980eb01ce1ba47ee80bf0dc908e6387813d0216212c084810d0fd6041c47f87ef0aca245411c82530492093c49b897912ea419c31c898b10e20fac29491410216212c084889f020e23fc07e85fd0c2a18444c3910b09f6121c8c7470f827a159c19586cd244908e609e891d122a08e4085884b0212227c08687eb020e23fc3f78565065203f418b87270de21df4484893700021d744c3870f0cb9242609e891d122a08e408687eb0fde419c48483eb1315247608388ff02120bc417488710c7225e248ac109027a227c08388ff064a158416182cb12ea48cc88549098216212c084889f020e23fc2b280fd062e1c9c378877d22821c3c4c384fb090e016439780e9011922e637886e7091648b2387c5fd0c1e442c2808698847304343f581c120ce262a09ec7ef021a041c07e8109203208e404f82bf0f8604f42a0854d0a8e121c240848d122a245c48e82870e1a21c438788b9036e070448448b98aca041c129824f1192239430a91408e1f159419481070f261e1c35c86250cb217f4307922e8e1b156c18f86370d890a1e083810905c20b9c476863910e104f60838239013e04343e182bf20320ca407e8109064a0a1c4648001037a094c45c887120ce246c36683eb132a0b844768639123a163c3878fed0096015402b86e311ca1b5c3868653027a17f408782268e1f094c0de8001020e0424192832b0022004c05f88d30122067c377810f0e1e04f24cac253037a000418b8af30dce473a45cd01904a60434083809f0f8606f400082bf01fa159c19586c705ce2bcc18b80bf0dce012c1f588b8850f041c11c809f021a1f0c80c87ef01fa04241928561132a0a1c184824904ae) (ReplayFast.packedGroup 6 0x16bc15f90190b3e0ca419286870a9e1cc44f287852066064437e8aa7201e3fbc13f857100aa239455a85ef044d030e08387ef0182027c80c813d0b3e0424061824904ae093c476889511ca18e443880c711fa428c91187310ef61e240758521122e18ec91840eb8d72189491840c7827a15941928561203a184490286ac8187030415f80fd0e561c9c2ea80c30fde030409e859f0ace0cac2ec85e51169030e08681070fde030404f87c3057e04f42cf810907ca0fac45688b50b7a170447e88d300261c42060c10b109603bc44a848d0d960464060810d0fd6041c47f87ef01fa24144c581c107d6030c07580e705da0ba47f5896d018e21da077c565065219743f7891d023203bc060810d0fd6042c425810711fe04f42cf80fd0212480433888710d8e24144c581c1018606dc2a384870f0e261c34e860f131d046607780c1021a1fac085884b020e23fc3f7813d0b3e03f408483130492095c1278877112a25d431c88710a520464308861511fa261c280848700b21a743bf87850026005436d8957115a0fac2e0898a8233042c4258257112a092443b8565228503be085884b0aca17f4077824904ae21dc8a1889481df04f419285610bfa03bc4c786ad0b26042c42585650232015402c898708b611542ba8f4a823304343f5811912ae06ec060810b10961fbc07e81790a9a151c246900d112a1bf448e831682f304343f5811912ae042c42587ef0aca041c08485670f1626040bc84ff09f622b47c6898682f304343f5810b109604644ab8013037617f4060810711fe1fbc2b280fd201a3f7c37c86fd00021bb449b808d2282039c44a86cb062d03be08687eb0232255c00981bb0216212c08388ff0fde14041618895091a095c07780550ec2039c37540ef858622542ff89870c0225d4085884b04ae03bc08687eb0232255c00981bb0bfa03043f7813d0b3e159419483250ac2089c22d810f067605e44c088b90e250b0e2fe856506521972077c5fd0aca0ca44c18973021a1fac1f2811912ae004c0dd85fd0182042c425810711fe1fbc2b28329064a158430085ff091a095c4ba898701de0154113845b021e0cc42d240ef8a021b243b080ef1ec504662fe80c1021a1fac085884b020e23fc3f7813d0aca0ca4192896f11fa1b2428082c3062206f40e08937131619742e088951306180424683e5002a25d408c822700aa033c7b186f901d21bb404642c392de23f4280810d0fd6041c47f813d0b3e156c2b3875d131617044c183e5002a25e436c873f008e0e5c01882c292f304343f5813d12de23f43ae898b0b82260c00a85af0b760304085884b0aca0ca419285610df6403c7f7805500b225d411089871fb211523aec6c9021a1fac085884b020e23fc3f78565065203f43ae89738cba22524b7c0c1021a1fac085884b027a0c942b085bf0b66172435685c51316260c00a84ff12de1bec067805512e6015c4ba497386520c947be822092df04343f583eb038204f42cf89538baa1762161c36507aa2612060c7ef027a0c3418782c7018a0b0c06082cb12ae25d44c785bf1316254c08687eb07d6042c42585651fda121c2468987241222524a9c95712ea04343f5810b10960ca419580011f4224da48ac69d07ca2b9a3a6c5bd0cc11cf61f58f711f1d1bc61f280150eae1cf41cb4695820e04243f7813d2402245402d80a10ce221c428d86c7021a1efc27a88110bfa03f4085860f0c2201cc47d88df090e016412786f080b71fbc48a8811027a48042fe859f021a041c07e810902161eb442f86710a3a21c436386950c1e1844039889d112213bc243824f00b61bc651484bd0976286c21985950de21d343a089bb1faa1d5c02180908d2b041c084885f05e214742b283292256198427989530d29245609e92010bfa1fbc2cf85650652041c08480a3014a19c443886670a360b9c48a886f05821a5c4a9c77b0f12248635c891b8c4a196a48ac107021604243fc860f0c2201cc432885b1227016c5144909820e04243f7813d240219c4438886905ca40642fe80fd04e6488c141860f0c2222c4449824f00b61c9c38c8202916b041c08488b5013e246a483c001136d24162b3832b0bc922563f78895131923f63f78107021244b2473c2e70d7122de2b28329064a158402a805900ae088422a8972914b027c4494895820e042491348778fde041c084897911ce028444a4867827a164c345868d10bb164c2e190508fe71a2c34385f122f11fbe0838109016e295a3b9c7230f0d1c3e2cb81628e1b043408389130fe600bc4b74689891a1a22385c5950de30eac1bd46d38b2a15c2338c55b063e1b0a327c00312a504f60848107016e04f452b461982ca058230bc10d02120dfc90f802d1eb648822d0c257091a3f122a7c54f0cca198c490454f920e23fa240c055019508e63be869a827b1fbc19285610a9e1ac43278109027a08e405281070146186442d8561064a1ac443782c109e6185c08687a920ce21ac1f581c10d9a042c3fc87ef0ab603f42b3832b063e1b1436184810be21a2c3ab875b0b32166c3be86d90d3616842d1886111a60efc0cb80110232012c00088548c3308e4083813d014a028c0848561064a1ac443782c109e6185c08687a920ce21ac1f581c10d9a042c3fc855b01fa0c7c12786190d8a189424087590e5e1b5c170913f10ba)) (q (ReplayFast.packedGroup 6 0x3042a986e90091031e08681090f5a167c07e854907ca226c2e085bd059244ac0db87870d35016e02387ef008a204412b848d027a15940868107021215843df885f09ea016c4618001018e21c40bc811907ca0fac47b89010b8216f44698687058e004c4f287691fbe0ed47f088fa818f041c02d88c3021a1efc02380450fde04f42ad831f018e0f941f588f712021b1436185ad0b7a03ba063c811020e04343df8001037a042442f8257091a167c444876d018e241448040c78b1e3e3a02dc5670656031c02281070212217c27a810d0f7e011c3f7881104ae1b2c09e859f01fa016c438811902f20f941f583df11ee240447c85c10b7a454c469912b11b20b1c34d82ef217505e63f78045020e042443881190a36217c27a804710221234365813d0b3e15942ad832901fa0c942b0831f02161b6c3c2873122561ab42c992050d1a17e42fb88b70dca090c23b90f882330c942b0865f0d5a198207ac00307d203ae444855280b704f42ad832906560c7c36286c30b2617c408c4047808a1fbc2b28329020e011c05080a31206197402287ef008e028405185670656016c063c5e52455016e2fe80470fde011405180a1020e240c34a912b059613d409e859f0d3a1dec3c48109240219c443886610a361594194805b0612248202dc5fd008e1fbc02280a30142041c481869522560b2c27a813d0b3e1a743c38109240219c443886c701fa06dc02d82eb10ed016e36381070aca03f4195831f036e0bbc46c81af0b2e097a023c0450fde1594194804700b61972061c66711cd011e0838109114602944364045808a011c3f78109113e04343d981c1120a22d2060c0e501da3f940474047821201140838869021a1ecc023802f23b6223a023c0470212011444f87ef020e21a4172810b100a03f419285610182197c13986ad0bfa19c443886c71212225424682570e521b5c06340c18212011444f810b100a04343d980c1000221e406182bd0576221444388928187042c0848045100a011c08687b30182000443c80c3112a095c365889f020e21a4172813d065203f419587290dae03ac2c980f50cde046686f814881eb04f42c98109008a227c083886905ca042c40287ef065203f418f8871240a1a3429485f901ea090c44b40eb82160424022880510f2030c44a8257091a0c942b086ad0bfa031e8e085810ca5030e0858109008a201409e856522824804308860f112622c403989128183011c0618109008a227c083886905ca04343d9813d0aca0ca407e80490dce031c07588950cb2030480e92011126266c15d831681d7042408680450f66030c02486e7008e227c083886905ca042c402813d065203f418f86cb04ae3fac18b8075057a0aec44b88851126090c2d985c503c615c2063c109021a01143d980c300921b7c3c486e7113e041c43482e5021620143f78625018e22547f5807500ee03a444b88b30d7218fc43840c7808e0424022889f020e21a4172813d01fa03040758317057a0aec44288930b66171406386310ae103ae0848045113e1fbc09e81070d9a1b1c4cd88b510e2164c33785b70ae103060858109008a2014124824f112e224c31c80c6808f030c0848045113e1fbc083886905ca04343d988fd01d614fc27e84f9115a22c4060804710e21a1c08c828700921b7c0bc878921e50a1e0858109100a04343d9800311520cd413ec33b158105e60608109008a227c47e82c10d92041c43482e50216201409e859f0aca0ca407e86e10dce1df418b869704ae17f432c88948233011c343810702121fbc060804510d2039451e40478212041c3f788fd01d613f445680450ab60c7c02388af22f21b0c2f88866808f042402288fd01d613e445881070fde13f4456853f113e0b0436480c310d20b940858805021a1ecc07e803101ea225c31c889504ae1cac36c87470092011c001801111521b541b283cc81d723f407580c18cbe156c18f810702121fbc47e80450182227a075c109008a227c16086c90186041c43482e5021620143f7813d0b3e159419480fd0d361dec3c287870f1206dc1248257049e225c44a88930c7221c429486b90db61894243871f0cb1030e0848045113e041c43482e50216201408687b30fde04f42cf856501fa15442a483e507d622b445a85c10b5a16f447e82c901861a6c3c381b70492095c44b825f1129030e3f7855b020e042418f865f0183198c3618870808b1fbc09e859f021a041c0609019013e1f0c075811901860c2413e82e3050e2254246817911fa428c39887810f061e1c37686d9057e0244444808f017e0f7c8168044857f1fbc060809f020e04343e1901901d6046406182e311b60b8416188ec82f31fbc0609019013e03ac08c80c3020e0424173887105c6236c17088ed04f604343e182bf027a167c0bc88b505d2234c2e2855b06560c7c188c6c30d8a44840d742e987d6004c0bb87130dce012c161c001238623220bcc107021a1f0c2ad8109063e16f42db85bf121e00b436186c5002a44844e34119821a041c3f780c1013e1f0c09e81090d9a1b2445a891f0b7a16fc487802d002a264a075c10d020e1fbc060809f0f8604f42ad8109063e06ec0e088d3116a16bc2df80eb0d861b14077c5f10d1503ae08681070fde030404f87c3038222d409e81090376234c2e0890f002a16fc85188fd0b76) (ReplayFast.packedGroup 6 0x43b235bc0bd00551abe2c28c8a8d3b160c63f4697a356191234ac2a720651a2624d806a8ce3140c285837a8cdf425c1bd866386fe0ce2330c4b906d918ee0fe90aa8c7302140374631810a003a313c2a7222d18560b2918c85d71364175913306f9184661b85831875180625c836a8bff07f48884459854a07ba22bc4590aba115a2ecc473082517160b290fc8b830a0483645bf84fe3cfa09ec187027916ee1d482b68b6f139402245b383fa0a0c0ee45b1984610bc63c45afa18611422d6cf7b013612541a845a58aae13922d0c421084630a2082c1050de1154608186888a9f040c2d0454982061bca2a1c103131113f61ed920c89df15ec8a844eb85ea4612274c35f22dd12b636586e487cb17b483b43cd8372176a02dc2cf00b50e5e12d91c886230e8c8f240eb84d203aa023c48d008d0c3e280892e8617165490341458af23fe20a1c145064e050a184c18522d908f62f9823c860f097404c42f18a5642f2175c59922710ba615280ba85c717ec85b42c98b3a0dea063c577018d030617c80c085870b6c8c142bf8932482215dc57723950a5618291be850f12748a0427d892642220eac3ff03a909ee2ba913684e716740b142498afa0d0a0bcc357066d05de16e850d0d5d04f62cd829481eb0c74193823e81df13ac2aa84e881d7126432e40c783220482060c67d0a5e1b0a02dc68102b20aba023c2570ca101162ad810702120c7c09e87ef018e21c402286c30d8a164c0774045820e04243f780c710e2011402d80a5014604f407580c1096a150c29f804702161fe412b810d0f521b2c2cf80fd0ce2164c337885d0ae221842e288d3005a005c4e7839722ce1d0c4e3827b01e903ae32f86708183041c08487ef018e21c4023804500b6028c08580a50ff2123408687a90d9604f42cf855b01fa0c7c075830704920304437869b0f0a1b6c1f283eb07be218443588630b5a1fcc36140c1827a011c36587ef008a016c05180a5020e042c08487f9091a03ac18380c710e20b8c42c824901821c5413d830b021a1ea42cf855b06560c7c0bc886102ee234c2e2831082ef005c0bb41798b6217240bc4249820e0424192856109e613c4277886f10c221942d8885d0c1a1ab20bcc32b063e05840d740eb820e04243f780c710e2011c022805b0146042c05287f9091a1b2c09e855b063e03ac0bc88d3057a030427984f110de218442e86c281831e1c2cf810701fa04242a9869b018221ba0bcc109021a041c3d480fd02f2154c1f283eb10c217044354179820e04240bc40eb808e1fbc022805b0146041c0858109014a1fe412b810d0f521b2c09e80fd01ea234c075817989e613c443785c910c103ae3f78109020e011402d80a501fa011c36580a3021a1ea408587f904ae03d446980c710e204f42ad831f01d621bc2d985c520a21b0a07ac2bd037606da075c0470fde011402d80a3020e042c08480a50ff2095c246810d0f521b2c09e859f01fa0b0434d81b70f0a07040dd86db10d6234c1f285c110c1031e02387ef008a016c05181070216042405287f904ae123408687a90d9604f42cf80fd0cce146c17380c710de13cc160869b0f0a1e1c36d81b707ca0fac0dd886110d6170446940c780b60b9c022851b0cce011c3f780a3020e042c08480a50ff2095c08687a90d9604f407e80c709e221842de85c910d6234c0e082bd1f39031e09e87ef008a016c05180a501820b9c28d8667008e041c08581090ff2123436580fd0e5a1e2435b40c18212043408387a907ca0fac43085bd10d5016e02386cb008a1fbc09e859f021a041c07e81091022123412b805b0bfa480406080a109ea1efc33888710a36031c00183e901ea03ac36d830f03761e1434e88d30b7e44aa063c045020e04243f7813d00b6480406080a10ce221c428d810d0f7e13d42fe80471022123436580fd018e0f9436d877702f1031e02287ef018202840838109027a016c900867110e213d42fe8047018e2042075c107021a1efc07e890124560fac07540c7820e23dc47a848d0aca159c19a824906c61dbc19d874111f6016421a40c1827a016c90087ef008a204408681090f5a03040018899018e13c427784ad11360cd413e889c818f01143f781070212217c08687ad102204f402d92010ce221c4178851d0bfa011c12b848d0d9603f406382490eee1de436d81b707ca0fac44d88a10b8216f41644249891a05e631391c0818f042408687ad0382241445040c1820e04243f7813d00b648043388871008a217c28e810d0f5a17f4023881104ae1234365859f01fa05e412488a101820c3c0dd887f0b8216fc44d89152255030608480fd102204343d6810710be147412488a105e203041f280c70e9a226a124c1c107d603020bcc1090fde04f402d9201008a13c427784ab095a226c56983a306722b0202dc109008a1fbc02d80a1102205e427884ef113a092409e87ef008a05e402d80a1021213c444d84ef113a04343d6890511420fac0e080471022095c246859f04e6039404789530ddd09260848249113509ce08681090f5a0fac0e08257091a15942b080490dc61b9c376876b01223e3c02a858d08b60cec44c4249821a04243d685650ace000c7c6889882f3043408480450fde016c05087ad120a228428e804710221234365813d0b3e03f42c3873c82330ca419581468183)))) (q (q (q (ReplayFast.packedGroup 6 0x260c8888dbf1efa09b4141827704de10848b38273117244cc0b281a11ebe04b412682050e321c6c3938781037e0e3a46ecf9323391d0e8b791ab0e8637742df88dd1c4a15cc70e4743a3561fbc6df8f7d1c2a32ac4848b3904da1d0c81f49098832039448451ab930a385c2c1898304da459c8778b6ea33b160c3f78de71e3d454605e9150a32712947a6516f9f2645bc2f48f7323263fb67f68e28a32726148d289851bce312e2c18c4aa2df45bc8ce91930b7e16cc6f05193a32646764c2919d0b6646962c18e64a33b160c730516fa29e45ba8c9ce2d1bce310a8c6cf7b00dd18661368619022d18e60f98638a30b01fc05e808500d924267a680a7121207728c1d0ab1e651856096861520d545e6842827f1cdd45be7f68f3099030684640516d9ef6157406f515183e601c28a7c4211b7d45060f981dc9fdb0a0c25d8fec9f331a7c7cc513f8b361a7c0c485d2921f166448748878b32221a482c0e5120944e6136908485171c8414551378202040c030513381fe040c03e512d896e3cea895c1f300c9442e2ca85e6a20717d47b950f983223d4a879c211024943c61f990bd83a2014a7f5c5951fd542ee25b91e69c1f160470750b7860a1b12855c2831305029623282350816020c0529084a1473ccc2f58f2ea12f0a048425089894a479a311c69f0c4541de2cc8f589bff16046ff5067870e2f1a832c4e3008941562c18c72a0a7165c875458b885e162a828c281130523d647a8dcaa03b160c5ff50199df6160c704500d8b062fd27fcc5831b953fbe2c18f1e9cd30a0c7344fed91fe102a7f5c3d107a60adc1d384cb06f53f961c3836a9fc31a3c2e94fdf8e9e11a27eec12b03bd3f6e1408f4e8b6f0c7c2b08325056216da702c4b91c092ebe1c38bae9fb31b143414ef58b0a3bd27e2c2851e9d3e8629a86c29f3b3804778c5851de13e3e14190849f1b37747c4c5851cd93df62118dbf881236fc19c4f718b0a3c32611cc231b3d1b7e36f81dc9e9707cc08a4f0781ca020a70bc5831cbd379e25d8dc491db23b43204dcd83e6045a6e2c2831e9936fe252898c9b57143c8574d8d8302414a6a1c55f0ab20fd4272837692eb25d46534d0191ea36aa677c5851a99036606c90ae99cf060c7a94cbb8842226a65bc58319c932be0c181249903166c0b14c798b0a3c0261dc3932071187e310817782ee187a61bc5991ef930a62fc8f74984716146b14afd8b0a3432579c1ff23252b9e2cd8f58947b46940c191d289931664264440f8ce2103a4cdc5991e9526560b2911a931b0dfc164438f8b52169c1c7869893170b3411049898b063bf24c3c5831ca9261613f89838462077a4c0c5831b7d25e60d3902c92eb160465749739bce16046f6497186a6106419b496f84fe05521dbc58319b90ec61d883b692db08042178f4292a705ac0a849379c1a15cc704492f8b063a32490c42f196d247e72e85731cc1247663e85731901245e20c8473081d245626f870a9227160c789490f89be0dea484c1f3017a100c0398905810a01fa082c4ff0209240e2c18ee29203363c2c18d6289a73a642c18dea89931e0c26984c90f5923fe056807b03bd23f677185831c011e0e1be878306f523ee0318079080d23de7c4900e91eb160c6d743cba0ca0f2a476c64505fe45ea473c39302e640e2472c42f0671238e09b811290f321e42bc85751e29237e2ab80fa91bb05ac39848b9917215dc2b98dcc91b734042bd8d42919334fc2b98d429187384c2b98e16917337242bd8f148ee71dcc14548b79dc215dc6e248b59df615cc77f48b399c615cc67348b19dc215cc77248af9d2e15cc74d48ad82d2045a454c573181922960b98116914736442b98d8c91430e4c0b9801e913f04dc90a489d84023d0a44dc39306710b6e16d81609127108c4494899884610846774897884610845d3486d90da15dc2be8ec0912b07ec5d34893884232ea448c5831dfd223e0a3811c9113021403e488789be0df2442c1fb022921fe2b686550c811dc625287710c1521e676285731d8121de7238d8304fe39f2438c691215921be140815290db37042ba8dc890d70d5c19a4869a3ee1022433c423066d21962178f0690bf0a9c0b0485d8842441242dc4250811212e2118178907b0094014851301b920ee0be8160876f0edc15b48118a5a4322407c137026a2c123f7c69d18811fae068806c8f6704d408a47ad8b620adc1e883788f171144428478782ca045a3c2c56d0ad60a640f882fb02c51e0e1e985b08eff071c3bdc02520aa00aa3bcc2d5032d1db6132865c8ec3098c24a8f7a8ebb02f405545bb85ae0b542dd832305ae0b5402980248e9b0dec1bc852d09c91d1e348866a8e8705948b346b783121ada3a0c2a502c11cf617d8a868e6309fc0a9472b870a1802168c3b9215d02be05782d08b7700ac1fc80248b630e7c2dd45a18b4216c2050c0a10e56216c05188e48e57029445240a1912225d405088de85a30b4406e47298cf20b4c356471f86fa480c8a747158aaa155c22d47138abe158c22d471192e2237403b883a8de71bcc471807510791bce03d8079101d1bc601382db00511b9620986e5082d1bbe18080fa8dd7322c2c08c7e8dd3042c084806a8dcf071c02946e58a06116a371c5070d511b8605984e68327064c0c682b48dbf059413691668dab09fc0ee458b8b16) (ReplayFast.packedGroup 6 0xc7c5638a9d14e62a445218aa7050616143a38aa5234e2a8a563cac70e6221bc52e4ac7948a3fdc55a4a1586621b8450a8ac714f641744fc4ac7a0820ca4192832b063e279c82e8a10942b0ca4192832b063e2a648208a148dc31594084856102161ba4036821b08a1171e2b2855b020e0c942b3831f06e2166491645b58b6a0dfc192832b032e0eac56345b58662159c2b0836507720eec0c485b50b8e1b82917c4a504da0112370c57106ca48bc2ad810702120c942b0831f246248cc2fb82af0dc148ce2ad81070212158427184e10cfe02ca918c5650ab6041c1928567063e011480a82aca45f15942ad8107064a159c2b0831f0bf217ec270922d808a48ae80a82b2958f26bc19a8357158d4136914904d217e0ada914c447089a0ada913c269244b072c0a34287a3420a1c3b68fbea4470be41595221870e0ce28cec5fb05ee467290fd20f0131131635586b1098a14348e5521b8932104a367c6c50d9e14d4893520f892a126c209520d83a201427cfc48f0a1a0ada10ec2fb05ea0c6c18c8227043a17bc0f849778a4a1b1c0e08f9e909f015402c805d109e25dc1318098a0f3114c83c8454a4130a448a644f186ce13c4260c7570eaa13023c7c5db0f1e1aea903c5770241481620184bea3ef15f409051e5897202a28f1c18302b943160e590c4a39f16543374eb783c2472c03480b89d630b5c07042ed85da03ca39ec2590caa1cf47b446858d3e164c90086850a5e140c2714e11847608240f64527883201ba18bc527062e1c2407840df80d601bc28780de9c0b17bc0f74d838bf6416c11481ed0e2307cc03146f38de61c426bdc5030a5e0ada6b4cd691af335e425c84bb1d6d35e675f84bd1d6135a66c18d7b096e35e26adcd5b1c22357425e8dfc9ab735a425d84b71ab535a67028d68a39717ec20a50e38ce2438a8cac597232947262ce815ea3833f4c90d911685b70b6c05945a58a06169422a4defa14e37bc6fb84251945429e8e090a71949470621784231c1946fe88b914d01dd46ae059919d85fa07c28c6c181041605842b581248e1f17ec0f644ef8e1e067a108c5ef042207b427781ee9bb317b420985791bb145be01383f3215d018e04380628b9f173c2e5913f85ba440e28686aca1c7123c38f50cb8a06123c29582b69bb337641a24669896e19a27f6c2af1eef0bdc05a4dd9868e432c20a4979874a0d0a490c42112411d0e25d8f4c8e4f070c3a14615834e38da309c6130c2a160c6ec8727078a25e463f4dd98b061c6474c89010cde106421084231e36376467246138e3216142c18f771c2e1c9c1e28e990fde3c747be902d0bea36fc67281a10ae210642108f691e360d3c30988ec9eef185438c85850b063a644808e171e3a0a947bb85f5233e07c27f3c1f302be07b40d08f85845204b27bbc2a521aa20ec0da4dd984263e8a30ac6150b06302c2c18b6f18fe00fc0d38039078a1c9a57ac16920b9185670b86150256160c57a8c7f16de039401b803f18152bd6094812b0b0a160c38c8dd90fde2dbc01f803700ea002230ace170b0618547be8dbf083231fc67280e51e0e01f42018085015202f403646158b0a1c647bb86151b7e10847c291a71d4e367457a91629f0b308c57c91631d51372e2fa85e91d4d18562c18dcb16de04d430a4f778b063df46724dd997ce305c5dc90d5220647cc0e18785036923fe0f9876690bf086c3b347198b0623fc42f87190b3215ac1189111130607cc140811f191923fe47f885e9a873e8c7c2806a91ff167472f411f834e41740968165025e047a42fc8dd10be1c641188c7f034e4174888816503e604b409788ff023d2a162bd8e60921303443bd485f90be385a46ec4210cdd217e63f914f0e3216145b788dd10be28f447fc57b1e35237601f872713060f141368f770071217e60a91a7182d1bf611886fc8f5b0fbc6a147838ae644fa175c59905d519562cd885e879b0f741e643118b2a0c42309c6130cae19548c6472786fa0de4252837f0e4d1c6638c8dca8f0309b405d468981a21a247d1474381761c6e18081b484df09bc26a87828e332dbc38c871a8e4f102c19a845d06a60d4238dc2311c2e04d40ef826d04e606840964719826a08c44c1906b029a04b237ed111034e04b4088905c8d0716145be463981a202ca311c263043d0b1e1368fe684ef129405d426f8f06132c3d640cf810218e40ed40a5819e0292102c5eb0b26438a052c8fd040a09fc1378277014a06fe6ef85811bb1029647e826f04ee081413f80a5037d09de102827f1bba081413f8283222244140f9841908421cac2c18e651cc2247c72e85f10c4509be47e826f04ee0b1c1c7c5811c4d0b1e70a8277840a0a0c052910508421cac2c18f251e42478c78b426f91fa09bc88284210e5638948298e1c84df4414210872b0b063c6c8298f12849b1a7c3414205897223fc7e341a986ae04ec00640cf819e06a47138465046a3c1c37541a9819e261405281a9037f160c73141a9814a08c42c186eb01ca36fc7be9111083233a40f9888900dd068e2c18f24819f1d0c0df8205049a37743f78d0104fe03942bb857b1e9a029c254810102aa1cc40ef81dd0352068c163822d1c4a2a1470e842103fe0c5c44d86fd019d093610281bf0e8636fc2108d010af63892102c1bf1f263fb20dfc743130a385c46e85830462)) (q (ReplayFast.packedGroup 6 0x233c4df88e1148d233e0868109119e009c4f248cf947204340848ff702ca00b48eb8fa8905f2aa447089c88ba70c9418f82af008a12942e98ab5152229141428f45142e3fdc50a816914c5174e02284a51472174c369caa714860a0c7a689f08ba748cc02284a5125a20bc5238a5d0ba61a3c33545d3802217b4192832b0ba606540cd857b0da5174e4678a550ae616542e9482f925a48cc02284a5126225545608967105e19ac2ca8fe092cf05947fb4955a46624b44988011064a0cac4aa859512ce47e40ca4967925a0114252810d0212174c347866b12f605a44b3497ba3f229ba4aac045094a0044192832b0336233c398816914d63d147a98a2092630044192832b0ae615ec0cd882f119e29ac0b48730919f0e4c0b78954905f28e4083810b157a05bc0ef88cf00ea20ba496c27f05022972495d241081123be272804505920aca474c16902a123868ef91d091af15ec87948d58bde18d2460c10d0212159c2b08f5b07764652441c109021646d2427c1070212495405a4847802e220a412c4a524950df608681091eb60df23f6c107021202ca3f4c4db24951f961a98ff08f7709b40ee411b8aca0ca432e87bb0652046c18f823f000e0d342c847bba3c21eea3f0c84700ee25fa3ddc7bb0652046c18f823f0aca1974003810d020e042c5158a7d151229d43f08a8d046a192c3f4884711e225ec03b834912fd1f8608d8a7514560ca418f823f2242164423987e30afa29ec52080a514ed1eee194811b063e08fc003810d020e0c94195810b043e1f845158a8914be29d40fe86f306921f8c52080e511c21eec01981b511a91f863f0834d000d1f8e195831f036a43623f0c32902360c7c11f85650cba16448f047c5821a0424192832b0aea40240cf45918be219121dfca57021a041c55987e301ca1f8401987bc8233291c4fa8f4d1461001e00389a90b0626ca003c329063e046c00383250656242c08c8a351455046e195831f036a3da208cc11911160ca418f823f023620949308329063e08fc445859b0aca0c942b3832b077e29f452f8235151a0d5c2f88a771eea40ac2ba865d1512087c2f381fd12561634496411b821a042c08d43bf821a041c118925b11821f14018893082371f943e280031045001e08c8329021a04242b38561063e3d6c4138591000e0dfc1e183bf0afa3efc92f81210236059411f922b11ae041c81c89bd13b226fc4e4813901ca08c446040078492001c2c18a77138a2a041ab87c787260cd2003c10d0216276455c89fb15c600fc1c987ed000e1f1a2c8c32b0ace209c2f389b311d2164412489ac904f06149034591821a04247ad899d0b360ca4192810b235226d42c8889b02ca106432a811d024201b42bd82208b230e4c2b281090216226c20c833500da007c4d08059109e164441348e9821a267c4d489a302123d6c19481070ace158418f83c3077e3efc92f811b134a08fc4d580e5046223bc460859111d1498e91589a8a4c32abc2c18a74945f0ca408383250216089c0f68a2f1562298c50b82010de5497e15584df008949760fe8114a4b70ca40868107063e042c0eb8231047e208c46087c500ee000c49983490fc928d62c18a34800f001c3cf411b82361952614c23515192b1e2fc82a703e1046e08d8c2894d326ec01f89e69277299c7c08a1c9117222c5638a7c921727bc46bc58313f5222e09a813914d11f5644180150fa91f86086810711ad1eae086810702121eac3f0890b1276004c445490b805e00cc4855259894a0dac1b683c50f55495e2ba85d2a4ab136c26f91d886fb474c1be91d0a4a725ac8e95159864a0c7c26c9159008949460fd8f42a49f07f45125159a2b20ab2926d1230561492e083810901694926084810b088201b2923c1fd0f65491619483250dd21e2c2be821ea48716dc8908f9320c9490625280b4a47f164c875478b8aca15843c551d9a3b216da431c57920563e442cc90648b6f156c2db47d387160daa3e4c38711c91ebe5678a1b11ca2ada3d5c10d020e1ebc3e987ab00321edc01a87c88f57043408381090f5600d43d447d3820e042400b8031002a215a3d7c7af002a218a3d7c10d02121f4c00c87aea47b156c08381090ac248da91dc5f1102948e65558a1b03fe2b3a91bc4e1016927a64d78087143521264f4899f20b6279a421c847108618a442451e18b0a4782559c231046e2aca91ac2a909ba0112446c1a71541218e0838109111a00bc43152338ab60c942b0831f246525ae4ff8a8302ca417455048d792d61f7c01888d6a0cb156c1928561063e41928acc10702120c9418f911f22b148ce15984e7008924662fc881491d70ca4195814712320a1a40ac59321bd1f8e0728107102a23aa386c10d020e1f8c3865231940210bc4f34873840204ec439522d8ab6041c0848561016a02cc15584e0a0cb0ab48324aa586520c94195831f154948ae4f790391389477e4db837f066a0d5c5724ac7827604e452f4aa593f240e44eb4a73938e27244de89bf04fe3d3250ac21b0dd1171e0a989f08b6b02cc272437d8b6a0cc40c891df0b8e05941bf810702120c9418f8a1514e60df40228aa5223e0ab41a79126954b01142b2855b020e0c942b3831f245529ce198819123be0594192831f09b613641598a730bf6445c08d857094e70cc48ef84d909b6129419483250656) (ReplayFast.packedGroup 6 0x9b41538a45210a296c1778a4f08a6108c203884d00ee2432177c917067104668308a4881d3041c08489eb13ce47744fb896b13e22394500836b0b6a12944fe804501cf05bc82740a78072046407380e9014e0e1c177842913ce23945738a0088530e1c51c8107021203940ba886110ae02fc0c28a210e5628742fb9086814f28e450d89f7017e0394053922f0d590bbe17789ed13ce27dc79c8339017e27f4918801f02ca16d2177ca39020e0424072817510c240e48ae40e9823203a41c381ba81d300e408c80e701d228e42b281090ac2042c56789f701ca05d442b81bb07262b2c0c28a65022e07cc0fe80731556189c22841bb91060ce20bac10d020e04240ba886100261f020bac10d020e042400c80170f5103a651c80e913ee03940ba85b51ea6215c565817314c905d60088a1502ca17ac51c809d02120c94195810b033e299408b81f300e6110c5618685014a0a9c55540e980220e1c074816505de448c51c809d0ab61584271804504da0a9c0ba80a5097220ba0bacaa5136103a61c385eb0212042c2da8f5306720cd420c807303e603a4535872b210e299a074ca39021a041c085811702e627f407289b51026000c3e040e7823200e4083810912d616fc2da80e71ea603a454a8a9d14c20e1c0b9910706d503a67a98107021203a41c38fe5094a12e4883900b02d2299a074c10902162b2c532889b107e22b2073c96b0212039c0748a1b159602fc1c9816f110103a604e810702120c9418f83871fca1294883804502d205bc15688d714d5039e4b58a39020e03f4084810b132e2a545098a9d070e02fc44d888110c2006c4008429085a0da40dd817501d2039c1ef91188b7f25ac08c85650ac216fc22d88250aca158422d810d0212286c56787af017e10bc42387b0904b0274192831f070e3f9425284b9008a0ab48e58a1d11ca2b622dfc851023200e42b285610832114444d85f7104a0ce41c38a95159e05a42df903d1555209619c838714ca205456545b58ae63e621bec65d0c81046647089dc807316d408c88c1126200e4470837c897b27dc25e8a0486fb28e44f289cf097a255201cc8cf0072209408c88c11262027451c837d059212942da89559e9a26e2467c8e102310df6467810d02120c9418f89c7056600b41be911702ca373453049319182209401c893122b623ba498c8c111a20462477c10d021224c2468c8e1137d230646088ef007216d408c855b0ac2139c51c88d1070e29244fb80e5125a029c2fd8417017e006422e8a1b1e0e3e041148a651b9a07b2468c329064a0cac18f88d112aa292452e8a4f12cf12dc1b5495592aa24b651c8967158624b456f496794723d343a184b915a525564fb860113f123462ad856109ce2342496c4bd1e9923be01c8825118248f48ad8a9502320e1c46884a5104a230401c915b152a3f9408c48d1a102472a460c825007223048ad8aa0919f156c1928561063e23ba460ca57104a16d451c8325063e230415989f123260112460c5b500720b242528a391e9a16744f791db02be3d140b289e71f0227b4835899e823320942da80391526456c46082c9094a456c08c48c1948e2b0455b84bd0231215e08681070212234442b80150f6d00d601a8154904b16d40aa89ff034e2a0a386c9bb1f0227022dac107021209b401c81ab016616d47c0870d104a445c8e881f30d262a8446089bf15ea27aa460c285115a2792412ca6114de0a1451f470d8ab615840228107021202cc27386e9a3b609ca2dac55b0ac209b40228107021202cc273832b063e16d4369c1b504e516d62da80388d5b0394054469394e229041428a8e8b6b47441368107021206ac059831f2382445c0f985b514ba28a44f28f43083211cc8ab45b595420a1452b41ab808a156c08381090ac216d201cc107021200e48ea803914721ab40d587e91556260c53c41ab835600e4349924b094a1b4c374870d23ce285a386d22d0212042c8da8dbe8dd31ba4084810b081220fc0ee46e9a3ce288a369c1ab007248b451c8aad0b3a42140ee8adb03e61b4c3748a1c8da707fc0fd8ad9234e299a356c0390e1a0d9434986d3070a1ab48e881df13911ab60d591d114720ca4192856106560c7c4e489db046a278c82986ad13be230479f89c28e1b00e434983870da720941b54693807228e45548a770fda09b44c145d38ab6158420084b709c21c3201cc31f064a0ac40d5855b0ac2011427382730342482c1e28a390072291481689f285df0c941958ffc80730c7c19282b10356156c2b0804509ce482c01c82ef23a22792177c045094a474451c89bf1b8a26e201cc31f064a0ac42ad8561008a139c13981a1078a0bbc4f58039007e2692177ca3903420f1481682ef05062812177ca39130627ba116ca73137106ae192831f055e041c08480b3119e174c192831f055e06ac8e889df13ca271c4df8281008a129479f87471382276c2bb90268357233c2e98a39064a0c7c1578045094a06ac52c8aa304fe3d3450041ab94720c9418f82af008a12943698a39008a1294496898314823d345028a39008a260c252866b1fee3d34364869302ce19b451c80fd02aa3ea4177822d0355233e192831f055e01142528a39156a2a443f68a45050a20be7a689f28ba74764192831f055e041c08480b3021a04242e9882f119e24c601389c6919f))) (q (q (ReplayFast.packedGroup 6 0x7ec927414d8ad615bc7ba9252827f0504000813f02b20ca418f857d048a05320acc001027e15f4216857106520cac0ac910c885b04fc2fc85fb03560794216415982b225aa0a6c55b0ac201147e984e3186e06aa09fc1410aca156c194832b029a11dc09f845b06fa0afe15f8a3888b7156c2b2847706520cac18f8245027e0cfc1bec88b1366269c09b89a8867f28e4083810b22250afe15f807b00f23e1a15fca39020e042c4148075118d08de2b283290cb608dc4bf89330b1e2b9211bc5650652196c18f855b0d8a041c11b88f311e218a457c42378aca0ca432d8a39021601dc3f088431046163c576415b9472041c085815b108a214a0d7ca39035e2a0a0bac9dd14ae2a0c0ba89fe835f08dc57c415b9472041c085885300f601e440d414d82820c9418f81af029a0acc8e0414d829a06bc00092490282156c19483250ac20c7c2ce84e702b505362fd800124920ca4192814d114e089a0a6c14106520c7c0a641af800249240a08329064a0c7c0d7815ba39610fc0ad41af8bf6000492481410aca0ca419284d9035e15ac3408677237e089c21f865b0c3906be000924902820ca4192831f2056056e113814d848a1c3a0a0c0010aca0ca4192814d0bea05040ad924908e6449c1f281af044e445c33e837c835f00042399127035e17d42ad85670afa3d5c33d864111d60f541a841af89b2472c8a28001067e30da0adca5715ae05340a0815b035e30dc0008109021a4024000857d15062774572889f14d906be61b800102120434804857d0f8a195400085750afa2a6c4e38a7114c206bc471415b8ab615842718acd1472011413684b91e9a27fa0a0c14d0bea00042ad83250ace0c7c0a082bf035609b41598f571ee6056c1ea845b125a27e44fb84638c02418c882445b94ba293452485d313d510b600083290656051c7df42bf885a05340a0855b0ac2139c2fa8f73063e156c0a686c3064a0acc88b85f508e6455c15f864084e30c7c19282b314720ca4084832b0216271450889a922be1a4c04387fe84a70e8c2ca85ca828305340008329021a042419285790afa09c4804845b249210b411384a5222e09b4194832506560c7c12981410b0629047a28a1088b700042be82710f8a15ac192831f03560acc8ed815e84e3156c2b084e704e210b60a68473224d09c62ad856109ce01141369233000215d41388a4914ba293430b896684e300042ba8579125a28144fe8a01097a1d1a0a0c001065215f41958141064a15842ba85790d6204245748ae315de29444d98a1f0d22222c05f887a84a70004194857d065605042bc8325044e28e408589bb13b227144e089df133a080409b8087104106ee194832b02920c9410f8109021626ac5318aaf156221cc50b41af82d205cc54e414d865200040a68579035e159432e856d063e08fc321855b0d86046e08d890a835f0c7c19282ad008a1294000814d0aca0ca42bc865d0ada08fc322845d035e102c56b41af863e00040a68565065215e432e856d047e3d420a6d243029a0ca418f823f0be6156c18f84731ee6191c8ac86c282eb0cac18f81af14720434083810901ca22343dc88590026232a0a6c14d0b6e4484832414d863e156c1928561029a0ab4022817508e63ed20bac325063e05341568045246617cc194823f223a191c33d8570829b156c2b0814d2246139a0a6c325063e493402241198002492491640e9943e28943258a26814f47641a5920b2459017e2b988d4800300048ef8abe8073021c02f4007820e04247e74001957e00e451c832506560c7c053890f0002004400389ff01d2039408c8195033605340ba82ad008a129435680bf0dc228e450b80a5143905d6053800713fe0cac1928001002228e407480e5023206540cd8577186e00e20a6c577133600e2074c039014e243c52b4007807215942b38363000d000601c80a7121e28e447089bf00020b2490584a5078a03a44dc40019372243c194832506560c7c8a284a509b2000453989d723ce1c32000c9bf138e28e4072899306ca0ca4192832b063e129426c800114e61ab47a689d70bf209b4138914d03e207cc114905f022a045c783807d04a6053423084630ed200dc0828338800326fc4e38a3901ca12945398f4d0bf209b48a681f103e608a408a811700fa0534000803681d33d34816826d1901029e05380e911a200e4177817501d20ca4086810702120c94195831f12d600b44dd81bb13ae272c49541bb821200e4083911e82eb03a401c82ef12d623bc0868109005a00e41948107064a0cac18f911f01661e2c1368f530b6a270c83689da81d300e40838109085a05d40538a49070e06ec074442d81d206ec4b580e9014e00e40838109070e0e4c5248acb0b6a447c3c540e9814e00e432f8a390aca03f42b080e9070e0e4c1c683911332292450d8acb05de25ac08c85b508b62b3c51b842f1586101c8f3852308c21302177c107021205d688f922c823305d442b40e9814e00e40748119140e1f8c50d896b085a284a08cc039014e03a4472811912d60bbc2da8aa3085a1eba177c96b05de2a54565816f02a24244017885685df25ac1778a9d085b0da41b583c5094a1eac02281a1085309b40aa42ef92d60cac18f9005078a06b43d54119947200e405388e50aca0ca408383250ac20cac18f810b0fc629642f58119008a) (ReplayFast.packedGroup 6 0x42d841938002064a0d5c0010889062e000921c82eb00048b1415b8002062a0acc001061105260009188828300048b2413f8002461a08cc00109d50436000919a821700048cc4109800213a2083c001232d04160008a8681fb000426740e980023eda053c0010ad10206000832e80f300047e4407580020ada022c0010569010e1cd8378806b0e8c2ba9129227500be1d18fe2800f15e445d4001800212940a04001800e043422e80e914720ca4083831f005e01dc03c800122b608fc3de8329063e03a48ad823f0656051c4838174800325ac194832b028e00040868109004a47dc1958329028e04340838109064a0df40ca87b510aa046445e402f8ab6159c01a802f07aa25ac195831f035a474c0008329021a041c084832b0216051c8fb837d0ff61e6440f8763037500be0748107021202cc13680e90fd20004084810d201200d4085809d1472041c07e832b063e06cc02284df018201d440387f90f2a1ff43638521005e267c4fc8a0505da26e402184610cd61c0420484f90e5901d6074884f0182000451c810d021602042cf85750b2a0e8c053807b00ea04143ce407581d2213c136810b00ea0054420810583ce15c2053c0e90fd20004084810d20120d9451c8329020e0c94195831f02161e5c40e88130d8e148400a810508c2275a040c32b04da0004084810d2012041c192810b065a066c05380811016046600989dc814f159c19585e7021a042c3d2879b0f4e168c5784081864a0004084810d20120cac0cd831f0366042c03a8013105600bc2e340758002042408690091372271c0178154808b0004084810d2012041c192832b02160c2c3d18819100a20e40cd802f037620d201ac0450b3a03a492f810922b6117419481070ace0cac18f80b5047e051c0ba837d104e179c194831f047e056c0858001021a0cac0a3817506fa15f40908165006a03a43f48109201228e41928271014e0dfc19d806d0442498c8d38ab3046d0116074915b000211741948325063e0464916823f07ca088401ac00106520cac0a381751f7e0df2003c03501d2001c3f48001021204348048a39027e02040ac8045007e021c42780e9147204340838109064a0cac0858fcf0356102c54c8a1d127601ac7c0816903c206543e680750f6d020607487e900020424086900906520c94195831f0816275a022c0e90fd204fc01f810d021603a43d184df081603a43f481ab04da0424085810d0f2a000454c90dd0f3605bc00c8ad507461e7a01ac0e9000e1fa40848a390216456c0ac8149006a0204043804520ea01aa040c081147105262058aac806b03a400387e91472102c1188a7a800f03a400382ef0291001e0a48007006a0114084810b00da10642028ad6808b102c50e403581d2000451c92492166137491a8473008a285c89c8a26800f0524003805501d228e401a884913e6102c11a89f91406053623990b2806b2a844b5803504da474c0a6403580aa03a40868107045a13740d7803506da055401987c2835f28e44f481ae845b28e40ac808700fe00d42058ac2806b00d41b6414d92d603a4195831f008a13742058ac3029a274a0acc40b1361001e0a4800701d1052651c8001029249240ac80e9055a1fb4136915b045a2aac84281dd15a248e423983e4845b03a48ad8a3906da0f1411689ab130626a2116ca39010e416c11689f314ea205c2398ab2845b28e4118822d13de11cc40b42ad81d21fb4136915b1472285c4c18a0e82b3042c000810d01d205249248a390aca156c1948107064a159c195831f12d6056450d8a1313420ab40229015055e26ec53487d30f861f643d18a2100ea05a42ba87e721a2282a156c14902b20004924896b23a626ec50d89e706560c7c0a6415992d600040a49249147205644fb89e9152a06bc15691d3139d0ab60858001021a26bc51c924913d200fc3d0879b08e60bc40b48a650fca002a0d7c0e90aca156c08681070212159c0859015100a1e8c41a8013139d056651c8149064a0c7c0ac8045055e472c20c8d83136d056651c896b02b2021c82d814912d60434084836b06da0dfc1e2802d055a11cc0d742ad821a042408588030f4220cc40b81bb802626e20acc10d02120cac18f899f06d60dfc016899d029b06b492c41498ab615842708141a49603a209fc40b13f1046e0f98f9481d303a40008325027e0c7c02282ad0562166c815811a81d30c7c0a08329027e090c08580010aca156c08483250ac20cac0a6815909ce138c92485f70cb640ac2b882210afa05241be817505e206ec1168875126a208c493805701d108b651c8ab3185105d615f833e82b30564116856d0cfe19d40ba427186860dbc1a84175800204240869009064a159c19585e504a61ba40cd8174845b05340ac855b0aca050426c8477000208b41b7813f000215942b0834b10c615c41a0924520f108b61a8833d06f1056618f8325027e0ac4252832b0da6000409f85b724920c7c0a08109021a4024194824314720cac0d989ff04e2223455987df045a00fc4db414d863e0504194813f048600040868a39021215ac2b7814d20120dcc2cc8f7306e206c42db834724920bc44ff83bf04e105362b7856b063e0504194813f0486000451c855b020e0c942b385610216139c2718f750b2649244b5814d23fa0d1c83f82f1044204943798a2f14da)) (q (ReplayFast.packedGroup 6 0xc841f480f1014220b42458031119a14c429e894b12a2199c36382e70eb21b6c39b879106ba160435c40318aae14542aa82e5009200c44a280790a6625444a486c700ee1b72024c0f30e0e1c0436c872d062a0122050c2b905be0b7416c887d05a624fc2c7808f128212041f4893f10fa155c28a855502021bd437f80a10f1203244668031128a01e4299895112921b1c23e855281e3155c00180a79ef620b2047c2df05ba0b6443e82d3127e0c8415c85470ad21f2c04780750b1e029c06580cd00aa004400a89430132015c19d87150d4e0f0a053c93f10fa01d42c785150dea1e2438087530142032446682e5006203c44a280a700f214b44a489511296199c35c8465097d032628a85310a7a252c4a882e70191028637a87530e021e2437f893f10fa163c28a8101014225242b388cd0a6214f429d894b12a2251436382e70cce1ae41ef84bf08be154a047c2d905ba0b7c43e82d3127e0ae418c8557093a124424f808f129e252441682570ab6032c37c86ed09ee03ec466455b813a156a2c7c09f01462334298894a8ad30c8c02940a18a2a24fc29b852b119a02842b3c2e501e5151e16f82dd05b20b4c1908323063215542ae85110d4a14342838547005601422a3c87d12860c1c49f894b005a1f2c00a854700e62ea433385658d8625422a3c07101310c1e02a809900ad023e24b849f00ad01ee16e82d9008201ec4a282d3127e0b9416f887d013e0c8c276854709f613d44a3894b0a5a08dc03a89490936125c416894100ee095c07887050dda023c001856480830b7416982d9127e0b9416f887d013e15642b1804109fe13d44a1894b01d20fe41fb83ed12821f2c4a689450b1a00c4079901b0e0d025633986c280830f5c16e82d305b224fc16f887d013e1b2c080832105721a3c02087030e023d8439680cb08fe123402a80898ad22522020c3d70abe24fc172809f0d96040407980411ec21d5c244847f1282252405383fd128a00c43e54041927e0b9404f80f301e20f5c18384190d960ae406680cb00aa02544168551091a022408180410eee1f2c1ff83fd129a25042c6860b0ca50c1e49f809f0d96040415c8947090a1d5c7b080cb00aa025402b407b85ba0b4c16c893f05ca0b7c43e809f064601ec18386f50e02159a064c6670d7501ee16c82dd0192252416f887d09f601ec2478946860f0b6416e80c912920b4c49f82df10fa027c19082b901960154183825500ad0c1e16c82dd019225243658321046e0afc4a5853512a20c1c246856984aa20b2183c2dd05a60b6449f866705ca0b7c43e809f05720c8c18386ba88d325342de85e681930b7416982d9127e0b9416f887d013e1b2c08082b9064611fc2b387030e023d8423480cd01921cb2234c32305b20b7416f887d05a624fc04f82e50ace1c143a8847f063213ec27a8947129601ec2ab849b105a01dc23486250c52254433986c080f70b7416c82df10fa13d44a584ed00f601d22b3c0f30062159602987ca860f04043c687911ec21b6c06680c987be0166008805880f70b7416982d9127e0b9416f887d013e0ae4191852b0a5e25244a886290d7a1e343c88f610e1203cc078803100f601dc3e5893d105a0144183801100aa0322240c4810129158630786588ab7027c05188cd129614c407c4095864202522a4c3e10eae3d840668011002a016602887ca80af015c4168059128d015e02e80571061149e17b80fa89e318bc35c41038206123436d44eb8c6e14d4362408f80ee023a274c65d0286051c0e58f5289cf0b3417a8044899f077420486030cd5132608a833703e6149a0a4c17b0292047225ec43700e912b62ce888709be0aac3f94271887e09c223bc323063206d40ae4461846a3ec222dce2503fa37aa222ce15027636ba216cc9b02723272202c13716150fae1188233192d0f6683d8df8877f11c403a43b1993e05bc5cb437d9322032a1b9c9211c761094659433f9126390a19eccdb03f63a1a197cccd1132337a196ce77070e3a0a195c32917da09fc5dd4329850a0a045db41958b96073c0ca43138a320f64278424f9c9a0e1c71f409188f2155c2b1810308ba024402b8059129624fc4a38941129a145c05184990d9a154c3ac894f0dfe1cdc2c680cd00220ca41ae40918ac60cb4048832b08f2158c0818517049e20342a980110dfe01447dd864f0f9d093e04286cd12b225a4051849900e602e4504409188f2040c19785170122154c366831312b2028c7fa40918dfe3f547dd8091049e24fa197c4790aae255c4a5824f1fea027404f833c865b11e408186cb04ae0cb404886ed0eb2145c4ae89650b1a1522196c6cb0c92117423c85570ac60ca4008880d0657014c196432982060144194832b065a13d428b832f0d961d5c7b0833f00ae250400187ca867f12b403b80cb013a0cf607c88d2865f258400187dc865b257400187d886570cac4af83eb0fa10cae00183e70fb50ca64ad80030fad0c96191832704410c7e1318094861713747e88eb720210c262988537224d0bbe15281f085b70a4c16d42ed8826204420b42118642098406f400180020842175c00124510afe0008f9e856f000482642b58002438a156c0010e3d09c60008dd884df000439e423f800235ea11bc001219508b6000826e83cf00041d841bb80023faa0d9c001099106be00082ea835b) (ReplayFast.packedGroup 6 0x1b342b183d70abe040419082b90632183c2b084eb08aa1894319895105ce487c4bb8fc3011620b2024c2dd05b201444a5803100820fb44a2851907ea250416f887d09ea1b342b183d702020b4c49f832106321bd47b087890eae12244a7856109d61894061895080830b7416982d9127e0b7c43e80511296028c27a803107ae0ae418c89430082145c28c851d1292251446683f307de1f2c4a080150382033437d86d92026012c001882c80830b7416c894305a624fc16f887d00a2252c05184f50d9a00c42b183d702020c8415c8049129e0104466805900ae1f2c00a8073019a3e9c4a4405786320b6416e82d3127e0b7c43e80310ab21b34028894b00ae2544051810107fa0fcc4a0894509120c4c32f86c280e71b340808015019a3d843ab91ff091a20b202cc4f5020201547dd8f6100e61d5a02bc2dd05a60b6449f82df10fa01444a580a309ea00c42b1855f06420b9c333851b00ae253c30785610c4a1ae43c68f610eaa3eec25f80550802115202bc51b05ba0b4c16c893f0cce0b9c16f887d09ea1b3401883d702020c8415c83190082233402b805500b21e4436d810308fe022202cc6b90c5218ac4a4916b1279015e28d866705ce028c7dd80770dea1ae439086250c560a2449e81d70485014636684190062158c2af82df05ba0b6443e82d3127e1a3c024894f00ae197c350867312a20b9c02c894309fe01444a4840d08aa015403c8525128a0fcc1f787cb005a250400a858d0c16303203cc2dd05a60b6449f82e700620b7c43e82b900ee1ae431282f080ef13fc1eb81010f1a1e447b086db201e12243e583fd128101661eb83f907ea0fb43e58941128a07042c685250f1d015e16e82d90092253c018855907ae157c18c805707f20fd41f687cb128225140e084890b1a0164354859f073a17742708765080210343a789490a3e119c31286290d82254202cc2dd0062015c1fc85590abe0b7c353805909c210fc01283bc80b3015c1b8860c80af0b7416c8049129e00c42b185590abe0b7c43e83210632250c27f8057081a1384361895100b201ce24680a680b30d9416f82dd05b221f44a184ff0d9a00c41eb810107a2251429283ca80af0b7416c894f0062156418c89490aca014623f86cd00620f5c16f82dd05b221f408082d3127e0b9c31485211f850126018856306420142018c2d905ba0b7c43e8321006213ec4a38049129e1264028c60f0cb9012616e82d305b201244a882df10fa00c427a894b09f6251c11b84ff1286152c29f84ed05720c8c18c807b119a14c403a8497093620b4028894d0b7a42a2028c941129218a449f82e70b1a153c0dc81b51271012616e82d905be21f401884f512960c64297809480630b7416c8319006201644a8804905ba0b6402c8951011e2504028894d07ce00c416f887d05a60ae4191831900ae124c2508949105a0254048405785ba0b6403c894708f201644a8808f128201444a683e7006201dc16f887d02020c644a7858d0192154c39686ff0ea6015c4a486c305be0b7416c887d05a624fc32f86731296028c902405785be0b7416c887d05a624fc15c8319092a20b402b80731f760284339894a81930b7416c805912a200c416f82d306321b0c339894b0a3a233405c80f881431b0489e8ceb0c4a18f402381eb0ede330c7b082830195027e04a894a80f30b7416c805912a200c418c80950141016616e82d900a22534018808f128201e403a80590932253c2c680c880b300c403c807508f20b7416c808f128201444a683e700ee0b7c43e82d3127e0ae418c809f129e163402c859f0d4603cc2908949092a20b402b807319d61ad402387750bad03ce2cf81010db61dac2eb409f88f2040424984a11292015c29085530dfe032c04e809f01f22332078c5530dfe03ca03cc07705ba0b64047894105be21f4169893f05720c8c288850d0a0e250c4a3894b090601e202cc2dd05b2023c4a08489006201dc16f887d05a624fc15c832300b201d42888507128601e44a5405985ba0b6406482d3127e0b9c0478941091201444a683e700ee0b7c43e810105720c8c18c855d01e2252424a882d00ae016429488cd22d624f431580470ede3d84079c55b019501662a88f6303820162078c5210c521b6c3c887770d72193432f85fd0d51032616e82d9011e2504028894d07ce00c428682bf00ea252424d85210c52150c41640a185ba0b64047894100a225341f3803105be21f416982b906460c6415f89490936024441640798202028c28d854880ef0b6416e86cd129a014619185e4809301d435286c280630b7416c808f12820b7c43e82d3127e0ae419185550aae163c018894300a2012436686c7129a254429e80790a5e25144a580b706ce292c885837480a3155c16e82d90642122c05340498b1e1454080854880630b6416e82d3127e0b7c43e858f0a2a023c4a0810105720c8c01887cb0092233417280510f2601dc050855307ce11a2050c2d905ba155c2aa86c712a201e429a835080ef155c28a82dd05a60b6449f83210906122423e8947129e25242b0852b0a6a18944a589510cce1ae2028c2b906461bfc066801100a101262c78515020214c429e853b0a6e252c4a889451292199c36382e707b613f423e86db0e461e4414484f103b500c616c82dd05a624fc16f887d0b1e145404789410202))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14041be428b85161c9207ec0fd206d114e03480b2885b07ec0ed43dd9fbe1cb2120c4d700e903c6078908b05e609021e6c3cd07ba10b21ddc55d0ac60eea0e7c1cf0bc91116282852b00e9090e27c8242811b0f3c5aa81371661011e023848d1fd20232221c16f207110fe2398350887703042fd864680f30a9486a807902c110d6069828f0165025604a841285ff137451b901105523f4430d868705fe28b436744338b3213641ba4431970a05bc61e43ef8aea0e8c89d831107dd0d6e0eb835b03fe07f45cb440f8b3a17cc239917711da1034261840e881b0f4c1e880750932051a1f7c34706860fbc17541198aee40cc08c90e0880b0e1c86944018bea0a9407943fb854a07a21fbc0d100490fce26d900106ee15bc1e983d1082a105c061848f0a1e01d2084c00f010a1322065c3d307a20bac0658109068d0fae34f8ffa87bf0aac86c83df01750f9e00f8339017a47d21efc30122d10f7609a813b194d0f5e2ab855d21ad0f563638fc2879f2cac6e081391b490f36588840516110f2e17e804487830ef42228b38877b04d409b8b6e87333c6c67284251df90dce5ab8b15085e2dea19fc373067e396a1b8ccc1198e108465e435b977a22545f44329873601d2126c5eb0b260932021c3d1008509f610d8f5310be489c310425f8ada15ac13e921b04bd0be6322864305f23e8218ac20d241101ae068806a8627105c20a830788e210ec03a42f18afa083c0a081ec85cb009c8a3802885c314dc29342df8ada104a07fc10101fe4792169c08f06f10ae62858074856b084c462429d841e3eba144c2f305fa02ca135c4e7060202ca12ac0d11f05092e25b8f48837b17e40de42478be611cc37242438d323f5c21942378b2e44c20f5c6731f55078e29683ed00e90786316860882830bcc092812304b605020e9c599205507061c9816f0b5506f615380f383de03cc0f841b98afa049409081f3025e018c7e684190fc9051e2f984150826130c23680748207136c048810306760d34208410387360e841a2843700ea11c41e9835081f317bc2bc8621028a01bc135809a81e709641399167233e0412078c1e103c6422a075c267028d033601f838b2121032e1a1834507da0baa064c385175d030e05a85270171029e06890070a4e02d2051c323064e087a050c4df231502462b684db0122105a04fc4410bb102662218a36812b1d8403640918ada15ac26d82b50829023e068916e81171dfc012408989b2105203dd127056a472a03cc1ef23de041203bc5f91fa209bc22c407387ba0f343a283ce80b30a7434682ff03e1015e29683d480a30ac411282f502bd012e1f58461192501265da8329177500c621d8347087600c2020c137022900c62b68414805b486486c8198802b17b42218412800b074c1e0400385ba0b6416f832110fa00c42b18003060e0b7416c8031002a1f2c1fe89410006251c1fc894306660ffc4a686cd07e60c6415c832105a624fc16f887d000a13ec2ac83d70abe040401685530eb21bfc3a580cb1f7610c404e894b0802138c272867706f100b616e82d9006200543e583f3128a156418c8048802b000c01882d905ba0b7c43e82d3127e0c8415c8319008200b42a2804b12820fd41f783fb128625144a680150a4a147c28c81c112a225244a5867309d644f44a7893d0496156c170883680970c6415c82df05b20b74169893f0062000c020887d128e13ec1eb855b01961bec2ea804b129a07042c485da80970ae416f82dd05b221f4001894709f60b4c0188041063224fc2ad80cb0df61cfc37c874b064200b400283f107ee25144a185250a320054199895112960e6421a86730b3e17f4371402d90fa00144a384fb07ae0404016894d0d9a03c2016c03d10fa251c27d83d707f60fdc4a08943005a0ccc00a8f6306822732020c32110fa158c1834005928e158c2a08483090a121c23d8941129e20b44a483f507fa13ac4a187cb12a20b9c002900f00aa0952002c6f50f12246c7b2400380620b7c16e82d910fa0404169893f06420ae4020894d07f60ffc1fb89410f96250c001854d091211f4245894f129220b4307827d01d6484449e892500aa0b840de824711ed000e16f82dd05b221f40188041129a0fdc4a184ff07e225141ff87cb0ab20f5c08082b90632000c02a900f0df61bfc36c80050aa601262928519013e2542002c2df05ba0b6443e8031008225341fb894307fe1f2c00a83fb12820f5c3658315129e012c30780eb000a2492001c2df05ba0b6443e8031008225341fb894309fe0ffc3e5801507f625042b183d705a624fc19082b90632000c02480510e760cc41ad405186320ae416c82dd05a624fc16f887d00620f5c020894d07fe1f2c1fb8943002a13fc2b183fb128201241f889450abe040438984530c1e253c365855309fa14644a4840d1295012637f855b01990106018856307ae0b7c16e82d910fa0404169893f06421b34028894b09ea01041fc83f507da1f2c4a089450a3201244a484fd08fa1bfc3ac8fbb0e6e0154001835b06ba0cc42c687130c1e253a001c003013220b2024c2dd05b201444a5803100820fb44a2851907ea25041fc87cb05be21f427a86cd07ae0404024894f0912163436d876b238d012616e82d305b224fc16f887d00a2252c0248fbb00aa00c402083ed128a14641fc87cb09ea) (ReplayFast.packedGroup 6 0x13647b580890b32016430684c5057e170c1e884328c67160c77e84d91ed6161478e42bd82d2054c08b826d03e64532145c2bd051518be0b4903c8c5b0804031462b88ca436a314c179164918861da8fe28ad309c423985f31ed6104c21b90c90a5f14bc2eb42f98bea0be40f842ed88e617cc7b582ed082615a4864461d870a434a30dc1150252076a137c26f158d14662d480738a3201ca30bc3850c2d09be2fc82a704de07ba30bc33906d6106425291ca8c27160c6c940cf8832033a307c57d0bd2113c13e42f18bea0bc414e460982d64172302c3211f05050610781408877449c21d8fd282831c3c0a0911685730fb415c45e783f607722f2c2cd055d178e0b481528bbb414458f45db8b063a722ecc5d90bb639a46b645db850209fc6cd45d99c6a3a941428d74812f483c04b45d78c82450c32345d58be6190411f8f5c8ba7165492b45cf86be171c02143f1a2a617421bac3230369051e2f98147099a10521a4c3f122750c4e2ba85950b9d0b7e16f8375088211c41a0834706be0d242b6831300ea142423642df88820b7c1a3403186ea00c22e4d1fb2276178a2b4c5590ad116b60ff84948103482c04082c886eb10dc1b08340806316b40218375093e0f4c01845ad860e15bc20985c706be16b420b45c78ad60d0a2dfc57d21e916f62de8411082613442b68345217e01d22dec5050a1610422dbc5fb01e516c61fc86e68b5b10dc24f419b864a0b540cd440d8be61034476446788ce1cca2b2cf9522fe262a0cfc31d033d0c1e235847106520c1c1ba856b0ac90c1e238846b06520f441a4830706811596238846b065215941af83428acb11c42358329093e0dda1bac043093e0dd22a7c165207113de7748ee10d223b92222c3af04910d161af8344874f1d74038432987420ca21cec5650b2a13dc2a7837883770e742ca81bb06f10e762ca83a7073a1114156454f87a2127a018c03100e90f3e2a68dd4811b02341e7854f027637c22d1cec90b0637ea236c07108da01b22c7c2850e8516366198d731fb635722c4cd391e12382474790511cad15a62ab852b06c60d422b3c5670b06383a2b3cc791c0d127e266849e8acb0e9c1ce80748ac321dc2b08285050235c22b0cf9b1ad5156e0b7905c865f0cbc2ad8ebb084a3b322adc42310c915462c28c1a8a97152c597454f826a0f3a2a6c5831c79152e58d8b33014a2c922a4c58316a9151e2c18ec68a03160c75c446d84c616b2218c431170e11b461c44ef85f60bcc18e831909de0572080c3850b5500661098e04802f0404280918e8027004c3d880171155004e00980190fe1151614c804488c3118475345419b0a34bc74180a51db1139603c81bd09c914fe5e48585182d14de2c28c048a6b302c2c18bc8897b133426184bd22ad14ce03491808a5308c40674525878a10fa290c5f903e246e434344c5898a0b6490440f9842603e2186c20d242d094628e8381238a1d5c36b877d0a42194418682510d36182a290c6090c0a0b1434d451d8d921b2c302450d923a22e428e88c3026a1484457850d123e069c28dc56d0a360552286c8c91186143428e45219172230c28e88c9123a1bf4286891e8a3709b47d281148a1b22e409a856d0ad641ac08a816503e605840af826d0342260c4578f8503d902a646188790a42247c0548079115e024428d88b48153228c461851d0152143445c81350a42247c2b5811302ca057c0d0891d007e00dc07288c88153147445c81350a4a22cc43c856b0a520dfc19c8419123a232407280a90c2622d2294c521123e0b2490584a5123a45bc46480bd0d591496290891f117215b42b58113110a04540b28fe7115d148628e891d117215b44618135034e045409681f304523d3c0f681d9115d147e2b584230cdd14765b8857316d9071e1fb81c71211146e38c88c88a23069c0a7450d9152302203cc56d0ad61e1403c4507830e11da010c02121290b7616e85c924310416131810484c3096c130870e89ff15b412e826303d902a62b684150826129422e9185015100361ab800c89fb0a64708804489f30d4c1e2835089ef480c1bd83a700e901fe072808700fd000e00186aa89eb080424844f1896e216a276c5831d3113ae2b6856b0ee21022233c74f08cd13a609b888489cf0e2c30044e38972216a264c8fb03b512fe8d186c2863f15f4909831f042a026c1a244a198be39040d38df4812b0254038449f898601d224bc205067d0cae0fe8490847f125c11f4049865601245e8828317b9127633287730d35070e0e181c71079125614081dc892707bc0a08f54892304ec08a426b863a09aa22fc5fd08bd0f7e26e83de8783043c1e04149864e0522243c26909d10c3e2438f9485970b2c187425f8ae6097a07cc44f01f1123e14d91aa800b15f400243d787ae078a044c5f70111094e2ba8252891b0a348c641e38a0a078a245c5070e51122629e90b6800b09ec1da8191018e0aec0028f97090f47dc7f182490da200142e840598bf201647ec44858b3a43da240c17320d511fe1c5896688f306c40e3913503690df61be8b2c886310c40b4816b171911b60b48173189911a61c9909088c3352c6ce8ecf014a3c2a119c233046a343222fc371084a10bc73942578b063c72023c257008d11566348c5d070e2e321d8c3b102d205ac5d1437d96da05ac5a4430f861e)) (q (ReplayFast.packedGroup 6 0x11ec11c86191e823b1457583dd0702180211cc2390ca5093e25c81a706d625bc82e858306fe059473a85b50473217474d4195840a160c0ca42038076240c2c9859f0bf21a542c18203034e15c4286851b10ba0232101c205032b38f442e8e60827b160c725400d827a00347828c0309022da209ec00d0076031409e80a882e33a5c78a85ff1a7d04f62738912818b160c60540a99dd612045af400d8152003205fc5830c6d02a612b80178be23dfa006c6490076005c00680bf01522e2c4e88bf313aa30041c28339066a10641a9848306d60da425a84ab078a0f1c3ad8739032a0d440f98bad08ba241403740a9807602a45c4872b171902a6054872b182102a65fb8609015209bc5e940bf980600ec806820510ba3052054cbe1014a2eaa006c00d070e18044c4400d80763b6c00b803b0152003462980a518590036062809d0a82197c0068339066e0e341c88205017e04f40fe8e84817f3a1c0528d32801b10841028ef5040a17c405f800d16c103160b9889b1142045c20c9150815300ec00b80c5081200ec062889b1dd612a401d80c506720e3419b889b0b0617e432f8593015204f40f9914d054e0af4725413da03e11f408b8195215a05c411c8734818b160c0eb80550836108409e817309020e4c3e388a112fa045c00e80c502660fa4101835d0e721c7209ec5f91dc202fe2cf8593015322c42b84017827a300c09e824f1fca0e1c19c83350906197c25a80a9200a05cc08088a11ebe0f6c08b82c50c06005a054c38719c202fc4b6801b015200fc5b382051e15093e01d8bf319a602fc4b68edd1142081476c413d807604f412782911fca479c5d2429185220b7410282a102e60e4c4be8f37026e335216ec409058f108c2108cda8543335c2198e82849f04f4127885d0b061cac28685f91fca3e2c6084291a3ce2e7a127c03b0b06319c01d813d0812108c2108cdb040a09bc66b8609196904f601d84b9027a093c5cf8be1084607ec434424f895212cc25c829106720cdc44d83e1049e0b1c10282a0858f227480f851d143232fc23e80a50c760f72150ccdb067a3d0a127ccd724a20cb209ec4b90076403425c84a500760a4419c833711360dfc1278455184204f444e8c6c849f0f8444d84a9096612e4252803b049e0b1c44e901f0a3a286423e87590e6e06540f9914d04da0a9c1508cb4858f336c7a181f3229a09b415382a11ca1093e1bf803b027a335c7a181f31c0a09b4153824f054305a4288413d8b2648042b9869f027a16d2148c42319b106563d9804106b904f614882a7032903760fd861a815316841028c7480870e1c820403b835e262405480dd0086243c1d28dc30152010c0a780dd0046221c1e284df027a0a8438c803b18550a860548043029e260209ecdb50e3233fa054c0dd0086243c1d28915029e02a409e8e7918be417437e816b1a4904f60a7890f06fe221c26f83d3014e134c38c9041192902a606e80430046243c1d28e410086053c487837f01ba008c054886b054102a65a087191639028619a833906a610642514023921e0284011911a808704f46aa80dd008604f416382dd1afe30d42cc81a711ba16144a980a91f26366216ecd7f0b3223742c182051b210b1e32a8d770cca35fa06ec0dd187e0c0c16e8887078a137c01dc1a702aa0b1c01d430381ba0b7409c8dbc85bb04f406e8d54854338cc38c8d18829f137c44385990a7104e626f890f0556436488d82dd095a0c0c34340dd827a0fb409c8901121e0e8c1d080dd029e2f645c786fd1761053e48783a3074203741bf888709be0f4c06180bd029e05a400f414f989e007c00d8173007e2d2a09cc3ed0b3204e4443890f09be0f141d183a10a7203745f3814f1c6d037626f890f21b2446c15080dc8cab06f46b743ed8caa199c44384df07da0f4c32c8e4118be1bf469343ed8cce243c44383ed09be195438c83d30186144c1e1859911ba08146a54667827a35fc32a813d0ccb1c6467e46558b3204e444384df0caa14e473c46558caa166444384df0a720f145f3814f82d2053c62a45398bf20aa432d85390d19053e0d3803b01c61e040a74655921e221c1f684df07a6030c05e85130786196432d8bd10caa311232dcfd10552412c05d46598556436437780ba8cab243c1bf859911ba006c00f8205007e059488d8b4c827304f409c403b834e00ea09cc5831b1d037616e84ac80870e942cc804301ba0c8c02986f081bb03740d9400d8272003209ec13d1ff1194e2c18e74874f106420183a68c3307f430c8f3e8c9b07cc3d9463d822e07cc1f346339cda305c2ad8f28827b027431e864d036604f406e86330c9103762b1855d074a0d841a090af088e0372319c63d0c6606f42c18e99014a3502327c47902bd1936326863d037a160c3278651877a3a6492e8f1a8c9f074c324464d8c7a18cc2cc858311ba192c2868f931f2218da325c3bd12fa302a324c5831d85190e2c28ed08c831614722463d9c2e18cc31e864118be2c1c63f8035208e321a320c1a70b06254c76180351e2518f62cc863d160e31fc1ab906b066a05940b588dd06fe321c2da8c888c7b166446e80a90b063e4c2b885eb0c6f161479042578b0a095a306c5830fde41740b48c0a8153069c4a98583015113661368fae8867108c92843d18d3e089a044c1fd114901664cd917708e2) (ReplayFast.packedGroup 6 0x12042c0853f167a377c6d98169207d0b7e15282df2382467431c42df82ea0b7a082ce15047e04142398f6b07da455a082c3bf01a20412240c20f05c607b4179839704890efe2fd8095083205e41a2c58116790416082853e85bf17ec15282ef09de470206ac44105be035485f8345077e16f222ad005071644940199090847f0e3c240823f08aa125c2414455a47617cc84384551c2512062408493092f09c46fa4493871e120411f84839bea0af623982bd08e60db41b583c506fe10fc7f9828706be1752240ce15071e08fc26985f3210e11542bb86351c5211ee1ef8ddc88ab17cc23990b502f22cda219c5811bf10cae140815303ba046e0b2811a847f36bc1c78473085a385411f801504e2378c651808d110908fe2f984731ed6104c252836d078a10fc86185d7047e0d7c6f18df706562cc2216c38f083717cc2398f6b08260fb6252841906da0f14880843e871f0e3c70a433586d213e419a41058bf604121f5c38720710f7e140902087b708d40ed81d708b50ec62be8564873713cc24e40d58aba0352099c33102650206040834286270e8c1894389851a13f20e1c32303850e0e2fa849284d70c6c135421184ce084204fc5f3013d0526191814887030e8c2e9407b8b3a01ea1b8c59307d5040e08183f2867b0e6c2e7432d85ae14ca057c509015d0c062fa8e1085c3043c00640f184b203c213ec57b04f90b7611a842c85a318646fb42bd894a3d72145c6191c4909fe03c85708487185c70e40d581aa41c210bc075098e104428780c283ef156416841a9842e026a0cac087001105366a58d49247e3532099c37108be108c7494129883243ea089d1111a2504161c390831fc9040613f8fdd12dd025e25c91e68083348c0ca8cca801b010400680970b0a322c00b8c8702d6041204bc041012e003437e85850b0618246a280171e2500360208097001a240470b859b0b06186419e902b16e101060208c5f0252044c0068901012e0104080813305c24152099c58502622e2c0a68b928253044c0068901012e0104099861b01ba07cc0948c2682672e3c098c8e9024e4852089c041001a2404625911b02ca04162c1906b160904062c180dd1849026615582dd21b10106196800d1202010404b809902020aac86c911b057a059408282dd20523322082d11b21b20aac2cd833d020a47ac58641019c82026601d800d1202010404b865f026206a404c859b223643a42c182bd02ca3bec1c28619022e0cd419c81fb03ee120c1218100813303740d4861b03e607f409980d11f46106419c837f0056059408981371caa026473041a98c3607cc0fd81290266160c19e8b108267160c65c41318cbe04f415590d90b062b14564813105ba3352094c0d103523e8c136841903be0ce4094837f1ffe044a098c1fb110a045c099813105150b8606884dd2166447c1709006820b401c31c81a9094a0c04204810508321faa1adc21d03690a2e0ed81dd045e0a2a0d4cfa32132401a020c0970222025c0d4804109d207ec006890106b6045c1c0816522362f621adc35b1c7909de0718276870301541c38117067205940b984190846446c51b84971cad010604b81a900760034480804115ea2fe2020c1fb0082045c4ca8e4a86b71e1c88d41a9812e04440d4432d812e04460d3905d02aa186c08881d9025906a6006890103522f6488d858302ca41ac58142bd87be42ca0d4c2bd012e00ec00689010cbe0cb41ad81a90b36446c2c1861902ca0d7476082051d890d761c3863c835300ec0068901065a153448083870672106451b8987070e0ce4210835d035239741028e6086bb2d2c1028b4c86b70e2c0b985ab022e007c0fe82ca865b393c2c1833d16b90af604b832d06ba2e6c01d8b9f034e055482e826d02ca0ec415e835b0c350d760068901223605948358afe865b00344808af5065a0cf465981a919710cf6877911a865b160c5884303833a02ea16ed0070c72135c37742c5a0e618e426b904a812f160c04b8e990d3a160c16281a712a63c4a162c00d120201dc70b42bda4023d9c2da40978b063a640068901012e160c77e800d120240440f98583055217e42c9859f04ae005c2b88ec30a1a1084275425187060942150c2ab21b21c9c88d424f8b0a3aa204bd0b309ba0bfc8088fd105520c2c2908259044e1a8c262400d8d3a093c04b800d0b0a160c78e84731a820054148c5ff1e35093e006814301fe13b409a809d1ef2160c1278e5f1a8206c40d380e5117d093e3268626812f025c07f81350b0608e64428ce4812f050c00680ff09a604d42fb809d1ef2160c6728d4101ca021c04b880880af11cc7b582470826158c02b90c2840704d4876419583f644420b8c4a51ed503fe2c18b6e81db160c5b9400d93121a7401d800d032a166c1378583040612e407f80ed066205c433083c7079218041c482390c32102c8f5910508f61d248158aea84732d3c68e906b23d23d320b8d02b02e103b607f84b90b36160c11c872b0cc2194c55d83c7079218048f5861908160e2407642399d8205c442e850d1f21080e137859b1d021864772902b1d66029469641958b063c4c3048e5e81db441423d8748815b09fc7a7400d801a00ec05683b51fc610648828902815b00ec0068593120612e407f8203049e0654819858304da02ac0568f4d01da08148828fc709f6))) (q (q (ReplayFast.packedGroup 6 0x9c400a8335002a00341388059013a01240c2818302ca00cc07280e915fa3532074c0e902e22fac751839320722d4a074c2831f1e260c5e68e21072640e459e40e580b202b60368e28809316748e4916705ea0dd402840338c8637d200ac0150066028467e4033802a347c68d80ad1a1900560508901014204dc23985f301ee09c402c81b1044a003407281991ed6104c26184cd0832103421f90c301d20e7424f837907fa15ac01985d9113601241728027002a01a42eb824506361b0a019c8d911f200cc3df419983620894250856111b103de8d680f705fa191a09bc0a1026e367c02c81371d52460c71341378142308c02c813702e316146f541379f1e45e2050c271001a136c1f98091013e47c420b841107a617b415c80c308720b0c8bf812505ae088204fc27101220fcc26d800d08d611c40dd81ad0186144c156856f082a0cb40f54059835e09c2020ccb503fe3942006c059001a027c02081470485010604f80411b8d01fe22e807e813f003402c809f028e095a04fc00d05c2016404f80411de1003602c813704be066402c813704be0104050817100b204dc12f80410019097e19e8307097a449a0ccc0411b4d04de02c81370332389c0a3c307006245dc1d0833d081a10fc19d8146833304dc02c8041052205c604f8e02826f016409b8103060e45dc6b18e291bd63e3c686413780823802050c0411bfd016612f861104e2097c15e8171057a0b7c12f80a104e2016426d83f3224e3dac641846b08e2314409b81ad242a2e4a02cc2bd04e206c4050825f00b21abc2398f6b22ae130c26684190286203c2068301087e430c1a9836307fa03a41ce82e50862066419b84a112450b7e312825f0d5e0af6620825f84e202842fd82bd04be16742db827f066a01ec13684a505be0b8c7a68d4c85c7167413f861285bf359c7a68d1084bf0284138805904be0af4171831505be136c7b5825685bf0b7c0d3834fa22a240216fc2df1cd90c5615e825f00b209c40508e2705bf11cc7b584c3081a0b7a171c0591fde0af412f80590142386c717847322ae10640bc8b3e857b161481a425f80b209c4050907d04be0cd469485fb0b3a16dc13f833500f609b48c98d8084bf12842d183cf222a097c7b584db1201097e2a38df8842f160c764405984e20164050c2bd05c602846f58eab18aa085c6bb84db1ed6093a10bc5851d520cd471b86152229028617182bd014237446d78d0320a236f419a824281430b8c15e80a11862310410b8c3509b63dac3574217988226146278171866a1aba050c217062a05c41a784db1ed633bc1f9837f09b6028426d8f6b04bd0d3e1a78cfd05063f6c7a08d1b066a35321a7d051215635bc19a8c2282e305c46b184db01223dac7138d0d212e37747b985ed07b505c61418d0d210a3d340b88e26862b37d418a8d7f09b63dac3214315862a349a10bcfef1c5102862ce8f6d24060d3c1e982170822126424d80a0866b11cc2f98f6b081e104c266920b06a2430c07443158506260c8428f4d02e237e2171c0411d6a3e7423985f3082610645af81791dc50af60d78291808200346e34271808223f2006c00d1c0109861af8444847f07443bd41a383fe36c2082cc9b03fa32b206ac6b10d0d027e082847304e217cc7b5841309a210dc10b85d706be10fc36188ed0636197202bc57d00ad01b62c281a280af110488780d50ebe3cf418f806c80831fbc0208057047e48ec2fb809f0b063c4c8438ec304e20af2122c123244a049202bc04106ca0a4411f800100ad05062fd8141041e0b8c2b581ed05e60914190826109fe047419a820f04fe0c5219ac2b300d60e5a18ac18301bd0a4604f829103390ba60f580708523134c11f809f00820a4413886490be611cc843891320a60ba2148c09f008211cc2f98291057a1922148d0870522439c17442ed83e64442174c57704620cd4888838703e60aec08f8bd8852308c47938f2b066a415c82881df06fe0e1c6768e67050630446cb818321f9097e2c28f8d20a23cca0f5c123218a0492020c09f008204461708ff8808308fc239804106ca015c1f2809f0836192202bc4731ed60414268830122ae17ec02b82ed086e23b42eb865d063645ea020c4d30fde08fc0f5847304e200542f6809f0082414c47a81111c2d010602085831b82421c6e440418b060104843861b03f6338a121c5851b9d08fe12b809e83d707ac269423d831a46ca0f5c09f11ea160c148819d8b06350207ec3c707921cba060c2a502ea0ba4246819c813f027c0608271040a090c6fa40c186ca08fc04f838f08e610ec11d915708323dac11e85fb0182164c00b8f5700ae097c18a84391bea07ac02280fd0bbe0ce41bf83870ba2063429a40c186ca08fc04f838f1ed612942399157018210dc07e836d06be1492060c47322ae3dac2fd80570872175c33d80c11eae431c2bf4243848608fa180d1570bf60c0400a84390cba1a5c2eb42ed8bf6449c8ab83510a061344861807506be1b9216fd15712e20d4204fc365013e0e3c082c56905d9027e11f85fb013e10b41c784731ed6455c25284d106da0f1421f90c306a6085c1af8d0519462cc43728fcd0002023204fc1051c2a08fc2fd82df08e63dac04f9157002a12946fd84390bae1acc14a866d04da114c0f742df8bf60b7c1df80d1012a110421943bf8bf6) (ReplayFast.packedGroup 6 0x44412b800b010215f47c94081801615f42f88081016e03de13082b70aae11d435f85d6816f002c2be9121001617c47bf88fd0113385c2c187ef1226302c0668b6e810317ac227827c80b31fac18f8fa280170034040805902b20204087800b1225020607b8059016e020407b805907de23d408d858309a6244c78d80891815046e2ce83a5090a0dec04782ac810303dc02c83ef11ea02042c1864b122502062ce83a5090a0dec040916f0a5a142427241058b3a06ba07bc8fd01ee02840828fee81ef240c4c480f711ea160c32840f780b223d408d80f701fd046e5bf87b303e6161479985f50236116448040f7896e04d43d99191081607cc1e2845d1f960d4420c80f6823712e43d99105081607cc7d7826d074d016602c8e1711ea183408d823d0fde069c1a78fee8237046c02cc10f00160162039c07306d5046e70b811b11ea183404787ef13123fbc0ce858f1201046e70b80a1023623d42c181cb0af2051c0b58f1902063b820e5c14702d60b8c1be92471e29051e8358b750bba2d3a08dce17131223d408d85831e323b845b68c7d026a069c28d8102823723d40b5858301eb41ac5b7405980b2244c1d186f705b1016607a8059028e261c2be811a828f0ca42c1857d028e41440818e80828f34747ed8c2e8237160c0818e4a81eb0bc412b405981ea46942ed80590b06351c118905d0236076a07ac2f100d903ae8288d3a809f12dc267400b8d3a002c12b40479ea6217c0a381cb01d5002e47a860f05e218942be859f06660c5c6c680f50d56160c00e8ee509ee002a00ec583021604341bf8b6f0a9e302a005c57d00aa3a045ae8bf5007e011c0b2817b003a169c027837f07c60e54124834706a60a1c1af82eb00161fdc28a8542866723d430783331fde0cd444880f50afa0bc431280550d2224bc2c18bff16ca0e2c81c803f06830594023433b88fe303219ac0f50b0611fc60540f58afa0bc487a8261147a32bc15b909b0ade155c23a80f5090e1912199c8f5062f0c5c70b432d96f640e460a4047824a04840f9812f2222181c0238008862f095c17883168653160c74690511a6d0c5e7f78fdb09a50c562be902680af0cc402b4313801a16ba160c2c10735033e2af80ce860f17d41c441f784ae0e3a0a3c21b1f8103e62aa81f6816f15e437b844f217e03e405b40cb883211b205bc59d02e2032c1f783a5028e012490c80b68603108c8de42fd81a201ac12e8f82847b09ec1da80d1004e08f487e42e98b263d5a162cfd105520b1216cc02f062617240e78323220509fe2fa827e852b08a40f440d59efe035206bd01101ae0b647e782952399020e15480831fa10b962f7821308b1094e29880fa810708a404141cf84a60d240e742e39c6605ac74b42df83a20fda0cfc0bd007102de0cf8162806f129401f9031006e0d9c071801b017a02da16ecf77200d06a63f586231f45051622781451f4606a43f542c389c2157c28290ae856312ec15891bc857b065c3bc860485730c9c0518f8285630e9c20542ada2de14b48dd42918dbe045a13bc173207d09c61d1890e84bf00fc8188151006e059c18b408589be221c05a853b018501be20c807100de02f4042801b0666002a123c38707cd034e06980b8839f0e040e7825284870a042f1407d810e01f2041c465010609dc4884235854a01e40b880350b3a47cc1398233831648620f5c59506f5078616c83d083bf15e40c541bba11a36b20cfc19f056106c62ce81890756438423c9170835f435490c91f2834717bc13f41998aba155c27041718b3a0c6419181b522e904e60118138828f482c7b684d5065105062ca90ea826f43f484f90068213155c06140ed884a2bca047c3a501a2023c80490af21ee0ff42e340e986960d0206cc48b07e1033e1d980d88067033c01980a101d203b417092470b063c8479281058af2040e7e584b70832423c1b540e98b0a033e07480cf1c3204ec019849103e607ec0fe89751c56113c0a280f780de0d4c31840e9967a033e06780a10b023424074809112e903a60fd82dd09223422072c1db03c2101a019c0a1071e00cc06e858516fa039425b81351f960dac199810919e503961708f32819f0d1459a40af801a2da2056c6191c19028600689890139027e1028dee813b00347054091846a1194067840680ff086c174407b8c9237d202cc5831909015e8529066809704140fd81a2806345542e64015885e18b2006c27100620054025800d04be0392018c031009600346114031802a09c426d809f224d003602586eb001a016400a804b028209c402b859d0b6e01ec13680af094a00c47a68bb11e8a325202bc05900ae34346a78fc51a35015e0068059002a012c0a080ad1f1a0a147a68f4f094a32ac59c807f224d012e02c8271002a097c00684731ed6455c00084c3099a103418090c3048d00c60c1864f1eb5005600a82710062051c0258c3504e200c419a8015188230c462a8985189d012e04880a080631bac00ac271002a040c0a38c2304e200541838031074a45dc1bf8147001a0274086816500ae02b40258b5120722f9a025c28303be08cc0258f37182d02761388015028e0c1c8bb80ad09a60a0c04e898319dd02766ee8d0d212e389a00ac09d04e2005419a80e598460246138859d001a136c1f98091205e480c51e83d30186144c0ac83c2813b)) (q (ReplayFast.packedGroup 6 0x3d4c2bd817680db0c8c1908219026d013e0278001034a160c746800b0112013c0d285831d7a06bc7a9806d032215ec08f90191dae0e14813836b038236220d7ce59034b013c7a9806d032202240058583034a3a0474e8e75225a3a5a0d2c5830b0a06940448f5302ca03f42c1905d190906967a981910436217c2bd80891cc605de2f4824504fa09a40bb406d80da01be72c8e91011203f4787406d80da013c7a981650436002c0d2858300de12dc3248fe501fa2f92037c583011201bc60741a580da022400585831c7a2f5c1538e6480df4174123808900163192036ce4f009e3d4c0b280891de621bc742404f811201bc036856d009e083c0f681ef05e604441598323064204de0c7888e8223083c068806b09fe3e0a027ce170112013c2c18e8d01fa3c0a027ce17011201b42bb806f0016069402785830b0a044412580fd1d350446791885d026e365410c8110834b385c04485831d023ba47ed8c6682233e8c035849b08a2140c2858167031e43f2036c06f022206bc0d280c91ee2022410782bb019206dc03685851e6a44b4796406d8192092c044806c836f083c09281650192161482e8c6e834b06947488111035e06dc0d281cb00de047c04481f90322085c0b38f6721f9085e0d781a5204e362a0fcc11f0112409c2c68167094a3cec2c441b7834a06bc0e581b71cfd06960e581af00de04440d2824b03f20aec0f984951d4d07e607e912d1d4106960e581af03f2069474341f98b063a040888421035e072c037811f01120a048de8d8702ce129426741cb839602242c18f02839706bc088806f0112072c0fc8f31032245fc063811f10ba368406883f703a23d2402284a505b907e60d7806f0222072c04485831e4616142c1811f0112217409bcf49094a059c09b8b268397022477b80891d16108463881a720ba0ce44b7816506fe43f46c341af9cb206bc088813d049639aa0e0c4a502cd06be0448e6e82cf03447f69006823f08647dc4111850e16140d7806f0016044410780c9024a05940a9826d050a07a417e8d8082230a1c2c181af00160f7c73a406f8112002c037811f0222059c08d81c1203a072c25b8f490b0630320e5c583181d07062bb81c10b06406489281a718e507064b380890b063c8c30e8f1882cf40342bb8089021e160c45b84f703810446005806f022214040058fb30112043c00582170b0611fc436411f8a9a261c09e811b21a6160c542406f80de032408f81f902ce072c29b41f9823e01bc064808902ce07e413c824b0aa109e62c28c1e83f3059c08f806f0397083c0928165070e083c1f3416780de0324778411f8016047c037820f024a0594064858520ba318a08fc06f0192072a037c089009e01bc08f8eaf1d263a1c1538be8823f01bc0278e910112108474284051f962fb2037c04f011201bc0b3811f01fa3c4208fc08903f2047c60e8fdb1721047e044838712ce324408f8d5283f3022477b81a59fb631b20b3c04f00de02240d2816703eb03f46034167809e01bc0d28279011203aa07ec2811f5204ac0aa40eb81d60e1c69e8c7b15c22b7419c9111130641741b4842b084e07d40fc827502ce03f213cc0891dbe06de14089831a5506960448421034a10147e58bb3023e2e520d2c089034a2ff47ed8b88834b108419c838d0722409c2c2901f081243fc28e851708fa06941188fa9226613020d2ca3307b901be04482e3153e06945ea8e49168e312401f8387067201bc1768d16834b02240d2840504962f720d2c4211ca62f4c54b8b4506720e341c8901f081243fc22e851706a611f42a983511a2a311c1e29111130640c40fa81f904f206940db42e39ce2396c7288bdb054f0e1c4b3404f809e002c73c404f8112002c0278ed51c863f6c630404f835e0224005804f1d7e4144690404f80160a1c140804f1fb63162143c00b01123b4a0d7c00b1c8105368b68f828197069c6444089801a032c04482a7218d022604484d2819702242698e17218e09b47a787ee8193083c1c14089931206bc0448159019603242c28ae7029a0e14794414d8672108479740c98196166c0879121019246bc04c826d0b06053405284b91e92236a0a6c98319f5032691d810f0b06046c1b583390192100c20c852882370e1c29a40cb8196002c32140cb8b36043c00580cb235e09b42c189831a45032e2a485f11eea160c62d886d17de139c1c58d7d132a40e2044c1af0cbe020404480cb02360aec10281f3222205342c28b22829b0aec0f991110b3e16142c18d51084243fc80f833908120d5428b8a3b04a1046e06585851e5242348a5872b08320f1423680d11b3d032e065923b02360a1c5bb411ba476189432f8583026e0a1c286814d0462444408d8c86850f42348a5872b08320f1423680d1120104de21090ff10ba407c846833908120d5428b837f094a094409b8a52829b18940a640cb9f1248ec1b2800b050e034407c80a7094a0db420483c50195022604481af01023e2415685770b3e197c2c18585204e08141718b81191e306c6d181a71e9e3f9418bc26d006d0b8e21090ff203e488419c84090a2e11f44f08250855b161431986ae850f346c0528d6e811348ec04481ae8193032486988da8397002c32041af920602040a3c7190339047e1189111023707cc08f411180163ad205bc15b02410206324800b8016) (ReplayFast.packedGroup 6 0x67e0898583001a013c0cf8ceb020633720cfc58301fa3c8c095c1ff2222351a089c583001200340278113033604ac6638cbd080a3302095c009001a066c0cf8e930f9239ca089c009001a3a740818e8c806f04ac01b40738b0601cc72580730012013c0068e3702ea0cfc5ec9221022501ce004804f001a01cc0ba8bf91dd6336477781af03fe449409581da835f00240278e790266226a039c00d0012013c0ba81af037a01cc666832f244101ce0b7858320ba05bc1c583690b5201cc89241bd809e2e845ce8ba3112e42320d7c04f037a07d40d7832f24423b2a0d7c1af224a04ac0ed81ff03862daa0fac009009e39e40999220837b3044601904317e106be2c1838b02de449480284430a320daa075c1f501fa3c440758ebe833f013c004819b033e3abc73e845f2441067e00482a709e239ea0cdcbe317da2fa41258bde82eb085c192819b02e9002612b8009247600240d781bd001206bc2cc8f59033e385a10bc57d048d067e0278cb7035e085c13c86490846160c48987ef1136067c6054279801a013c1db800d1dfa3c2c75e8b69085e05e2123cf951f7e091419090b0842f06bc7b78008835f00040d741c396f2410c5ac41af8012003402785831312070c65b839916de40440f980630339002600081af0012003402782570802160c7f78989120206de1cc91bc835f00240d7800d009e070c4c441af809e057406081af01c206dc0e8c6ef21a903862aa853101c207aa0dbc04f0ade06da0e1c5831b1e23f465b84e31e3506de060845905de412c2aa85311d6207aa0aec183091a05742b580790f0a057c08e81c3036d05762468183147a45f487a856f02ba20f40e880450532478c17d81f084230a9417791ef079507ae15280b8801f46c406390f1219d002670b8001009e32dc09e8009001e07ac3f7819f8846417419c851f02ca0dfc0a881250056352c5bd81f3033d07ae004800f00f6003402781b8801f000400741cf8afa0e8c0e78347227e0c3a007c00f0197013c65b400f801e04f400480cb1da62dfc4258f1e81970b6460c8f2b0ab63232007c0cb001e04f400486432082479c1bf84a503d60ab2065c00f00120b64156400f827a0024065800e840f165486f400f8b063c6c2c1885b094e12c403d8425226e40ec28e86252082458423e83e10a3e1d6c1ee800f20b1032e09e800905b208440f98583040e305479380cb2249081e2128206842315f41c142078c161a4478941f99f5a07a20e5d1a10ed906e62be8f47067a0e944bc8dab1f79002600080091205054682e88e502ca0dfc0158125017a44aa004c13d009e00240a88cf102a2013c1258cf482a3108c0a88fcb1e61054621185850b06092c5bf904311ca40ec8b0913706aa094428b885a811304f4027800902a206e40448ba6837310849108ba482a3108c7e581510846488460e41518846092c9108c18801304f4004804f199e3b3c2788ed2827b00344c44009801204f40a880090afa040c8d24151801200344c341278afa040a004c903001215f42c181031e3d003e3888382801300340278d3b19c22da42c185850662021c0dc816502a2049c095800f0012416c03e847d07d2148c23383588383283427041b7840e01120aec079054a12348be82ef23c6057417d804482eb426c8fb41139966390c0ff8112829b16541d18106827f0e4c8204137826e31540d3912f206104de2ca8e9e811333e41538cda809f003402740518c7201ac0718888809f013c06f800b00f6262426981370112013c2b580510af602242c182111a821c647714137829a002c75e814d1d2205340278089026e07046c58f0f215634ea09bc14d009e056409f85830b0a022402a8d3b16d23c347828c771db6300c1188137072600fc91081db1e1640e43018340827f167409f8b691e0a31dc0ba8c02829b02040278089001607e40e5814d0306339c0248d771d0a2174230414d809e05640e581f9009e161410b8d8d036e053410d81f3011208447418e8b10e23a1a10bc159048d072e0fc804f0112002c0e5818319ce32bc024846103e6085c12591111a9d085e6c380a51a61072e027815903f2013c6c681b7029a086c0f98089039608446c3911103ba0a0c69a41f98b0a013c04481590382085c12381f91ea604dc0b28b5317d6315c1f58e88848f3dcc7548be71d3e32ec6e54217809e07040ac85850112072c0fc821b1ea604dc0b28217048e305a10bceed17f60e4c1f341f9838207e4108c2111832092c60a4211a4423f9421084b71e6107e60ac8eeb17f232ec77741cb8b3a1c6409f8d49176230c4590817582ca30ea028c183235e01b40e0805081bf083c08e8175039615b40f781ed051a037c12e814c8397083c08e81751b1a06dc0a641c1830643f41fb890903a216c4090856b02bd05760bd8121038a057208eccaf030615ac2b6811d02be470c0f6414d829a037a0dbc2150422048a0d7c181052611da037c5570a5614ba027c04f1c2e083c3f78257034e10a47d7404f80de013c044800b1cf239040bbced31fb6317a027c04f1c2e3d4c0b2905d0fdd013e027808902ee38dc0d78ea718aa3aac21081a70672445482e837f0b8a35da0d7cea718aa2f9c5a88421034e00fc19c846920620dfc74f83c5219905de02780890e3205dc0d2cd4f1fb630c20bbc04f0e32346a09bc21b10be)))) (q (q (q (ReplayFast.packedGroup 6 0x140c811419b81a201dc15281eb0c7214c427085030a0a1fac7d190fd04c608340be8211008a15bc13590d48253003400581d700e238ec0888db705c2391c25b8b43026a0454094840880db01b40b3418991ba38920bbc0a701a215542ab83d30626408a071c1a90b763e8a05cca0d048101f613680b9017602f4071803903b201f2041c00d1c12342c488862b0972388c0418d6080cb108c032413d827a3dea0aec00d214e423208ec15d041e04720bad039188105b617e81ec82470a0c8a082b0815b1a444c7408b813202b406890e10312022a088c0d1041e0444091806b024a099c0ad829b051207a2059c0b904a602ca0aacdfd070a38220a8c009166505360688fa300d6126c22885550996030a07ec0fd00e103960ff80e4829309cc11b8544827b098c133812282730b1c8de403b801200ea09bc5f7026e1c4c20a41378bee105481b8715057d004e00987d512c504ce170804082573e4c0fb40518112377470e812b00a23432095c16b021501460b5811702a607cc0fd81d904da0144655410b8e62358a065c0a51ac502266f581f7001a02248298e0b1c4a032c700810b1bea005c2ba8121820638a2085d0531c4a032c700800d1c16042c2028bc8819700347058035229e37d2044c0891672387470080cb0b36044c6fa902b08b6124470a4113a0923852065ce01001a382c71480cb020615ac2bc828a819737d40068e0b1c0238a425b8f3b1c3902262ce80cb03ee0034705810f01123e4c09c8d630522116c2bc8df5014a3432044cc411c3a00347058e290112385459c8d0d04ee379c5e4808f1ac502260fb859d1c3a00347058df50112044c70a8b3904ee34345e480a5045a358a056c00d01a203e416180a6811305c405680890b3a043c8a78e2d1c3e310c59d88e71796343c6f381211ac902b62ce800d015904860d4822d05a6155c861836f014d044e2f48f730aae11bc25f887e821740cc07fc26d1e7d032e8f58caa805f0cf416c8311035600ba044c59d05a101c6269804101fe01c404486ae80e317d409a869d034e01c2044c1a7026a1ecc0aa81f304da0a5409640718f6605540f9826d214204b2027cce11e16080c5b44041801223d201bcfa300e2036c1594009819600dc0ac80090226160c07e8e5e801300241028fee806f044c2c18b6f1a82095c004857b0462416c888845d03e61d9c122801d04d2096c2c8401d8bd215ec09282450cae187a004c0cb0082002402780370b3a00740c19135239206d41928148803b010401b801d0aee061405f401d803a010401b8089027a3c6c5bd884b1d9d0226085810d06fe0594044401d827a109400e858300f6244c44d8c0a817f47248b382f5036a0714090401d806e010400e87ee81130cb464440378b0602242c1800d008200dc05f811902563c2c8218f148257010405f8119006e052c004812b085e160c09b81ff208604ca09bd08d1d2d04ae02080bf023200dc2c1800d085e423477d40bf806e160c05f842302564884606412b8082056401b80bf0846488409585830b0a0542095c009006e02fc198800d0082066c0ff9093025606142cb81368257092c60940bf806e00347858009017e07fc88887c9175902fe3e48be2806f0104004804f006e02fc7678041006e013c00480bf0b06053473a40bf830615f47ca83b122fa141c11040378b06003401b8eff1d9e01042be812b224202fa095c04102b2160c791833b1e2900de0208159022607fc09e8425025600dc0a6c583033d00de2c18585008215f48908b6f0a7e3c5c27381dd03b6102463f8d9304da00da095c113027a13c42c1812a826f1eec0b04133a20a076c0ee8409045e0b0430540418082385a075c00d03710106004804f01d601042c28cc519e6309c91d8fdb19e9010602080eb001e15dc2cf8585040e04dc099865f1f26428c29f86af15f62bdc0ff81a720ba444436a81dd03b605b45be41338b3e003c09b814d001a04cc0bb4137801a00247488be71d4e10945a88409094a04da0b6c16d04ea08ac12f40eb8082044c00680eb028e2622099c1a50e3208c47d48f0e81d703ac2be807a81d7013c65b8041001a044c02780eb0372190c7678f9303fe125476940eb8012013c0ba807a8083385c027858300823364044ceef011207fc8888d308113002474040418112010400680eb0266032a0a8c4230cbe410c8208409095e44dc19b840708fa09447934133826600242c18585009e05440d781bd00e715dc15d80c700e6426a0ded043122506be2c18ec5033f07fc8888d2282a33ae47808eff085e423491d8efa8267002432f85830b0a013c73c8cc502662d4419c908d066e44dc1aa8151081212bc1288ea124763ab20a8ce9524763a3a075c00d009e32dc2c180eb01fa3b246428f231e06410c21781510aee3c62075c009009e330c74e8e8d09e23a6a044c57d0b060024027807318fe427482e4073864e0c9412240418012013c0758e3700e601048888d1480e703ac03985850b06022491d8e6281d701cc07585830b0a067c91d8ee6833f15dc0cf83df1fdd067e0048e8481d701cc2bb80eb2476044c2c2804f0b0602fc67481ff22223512089c00909a503ae006804f0226067c07580fd035e06f467c840519a106f607e8043001a3b545ad81ff10b631940ee8d69034e0c5a0d7c04f175230740ff91111765) (ReplayFast.packedGroup 6 0x84026805b05d60514071405b804a43f4010805309be042428284d700ea1a2402683b9040a0166051890880a7009408490fd07ee008402680d1008a029c02990250126155c0518371036605141dc4045804a04241fb806b0d12014c1938f7a804f098c0de4025804601340138319004a401c1518166804b01b40f980d1009a008c0108059094a0094298863904da01141bf802701160c6418e8197076a155c81184190672019c02d406d804a009c2ab831b1ef601aa022c0250ab20112033c1dd00e1016e0ee8e30804b00942ae85030251009602c80210046009c18c831d032e009415185930c720c1411e805b0bd646da02dc31b06320084006804d043e06e202cc0210046009c18c831d0222065a013c023009a034405982cf055e0214010804d01a2008c013823d028a0532013c0d1009a003401180b3059e0abc099805906fe38041b584a50186155c2aa80b50a7a009c1dc818d049a114414b4059804e011606890ae804f0034010804d01a202cc1678023055e04cc2af85590ac6030c252805b0cf2137c700836b06fe009c0d783ff07fa065c2e59017204615cc22840258046003402684e102cd0086011800d009a034402c8021004a009c0c78167008a14142ac839f09c101160688021004e011401281910046013402c818f02ce14141dc80d10042009c011804d00b200940c7816709aa06b400683d7218611b2010c059008a008c006804d01a2023c1fc80211ea601b428281b90432019c18e8052811f06bc02985590ac6023a02cc04501a2016404c855d0ac642bc06184df07720644063823f07ed026602c808f808a003406890230186140c228821b1a86217a02cc045001a03442aa855709ae02d429d9023110e114487c80f8808b15f408f808f00b2155c26b9007054604f4035821502b6011416f80b680b3034404c82eb00b102661d7802707fa0922047c08f009a15f408f8023001a03440b381c10ab242bc1bf84a50012022e1b58e008047003406880230116026c22680990c7202d415580b109c103ee04488f48133022c011800d01a202640cf8527016315640588f5b217a16fa058c8f50116002c02680888137022c02687eb1f46098c058809b037a05147f88187035102c6011800d01a218e405a82ab0332408a045c0230115024e2ae850b2045008e0688023200e02d47b682f70a7603ea011c59d004602c40b1883b0e35008e31c829f0b3a0b6c2658023001a05b48e4817d008a0b4c047822d07ae024c3f58449062505b631c8157038d053615c82bc82130fdc1fc90fc80cf0abc059404d801a034402682a503d6066c31c85310dde09ca026c04d03ae03440338095021208241068213029a38040d28071091e38e47248e51008a108433181ae829b0444033410980ce0424088c59507560b4a084c04d0356380204ac00b07de3802033c09500ce0c64190820d051e07e204ac04d0222075c04a8e0100e236e47268e391c920b840d581bb1ca5025604a82b504260bf204ac14d03ae02540388109200e18e4298904b03e217d47c64109841a08240eb809500e20a6c02281af06fe39ac72c90d31c8102560a78109022205dc31c843504da0a6c47a809502da053471281f3041201140d7837f0326070c6f990d31c11070e0b587471bc105b6109816c83733e8c225806a82ef05dc0a685ef02d905de0e18909038606e43f5821321fa0ea40bb8450838707cc0888165022e23d20dcc111041a082406881bd032e06e418e9149016506f6068877b1ef605de18e88de821303442529007051e019c0bb90fd037a0ea404a816d0412084c0e187eb02123dea0e1c4a5200e034405a84510aae149a0dec17707ee43f41fc84a5200e0a3c033829b01a202d41dc855501f505de2529007051e019c839804d03ae05dc70081a500e205b47268e531c7239240ddc1f3042621c47284177894a401c1478111032e0c9c12a84a5200e0a3c033821302ed06e6803828f02ca019c1369073012a05b40f982131c4a064e0a98dd71bc2376c4388dd4812b17bc0f2814c80cf013408880d1001638041d281c2809b044404a83650326066c0269011033e0a3c03381971211019e1b2819300ce08f40d24193812a013403580d10bf61c3c186848f04ba011204ac04d064e0952033c16d009b0d940688209041a0254033848f009a0112033c5f903ca067a026c31d012a0d94068804d0aae03ec2ab855d1f9e48da026c04d00ce04a60689022812b013403380d10bf60252026c20d041203443f581930bf610e42478045035e01340f3830909a202d2026c20d041203440c985fb091e01140d787eb087a110420c812903e60d9408883b9009a00940b28117037636920c9c7eb06ca06e40cd820d04120444068844d0a16069487e81af091e064c0cb41b98fd6106410981b908a208f40de41c3805606bc0cb41bd822223d4094836503360b140cf826d037a375c8368e08837b38748368fcb1bc106e6094811111ea1fac0f980d10ac6111c857837f037a2cc42488df082530d94068800b001a066c09481a5061a123c0d58209008a06bc1bf81b9037b42043f541b986ca003406881ab00ce04cc811855d0aae138406141af81a2009c0e690fc8357002c0b681a58bf217bc0cf81e505363e8c035849b08a215542af850301f640520cfc0d1200e18e429884e10aba)) (q (ReplayFast.packedGroup 6 0x5fc00a800902ae06d48cf821d03d1013e0b8802d036216748f982a521aa05fc38d8302805b0054004817111ea00b42ce80150012024c02791f321aa01cc082404f80ee00342ce804f1b3a362c46e8d7e809f003400a804f002a01dc015803b0112005409a90ed1efa3b3a044cb7f06e646f203bc02b001a005401d8fef011201dc2c181b7009d01de6ce8d9700ee2ee2049c59d005a068c00685ef01e609b400a803b120202447f787ef0e860672048c989002901ce039817d233e06d2044c00d0b3a005401d81df074a121404482c880e700540b8802d0b3a00248f990d5020a0fec0be835a805b134c015800d0b3a005401d8fef04ae160c4c4891301da3c6c7be800700f500ae67285830029007e5e48021195500560398e01013a310400a8df5005a34340488e25003e38a425b86911222040c1b68409081615b41e283c70792107c20e845d0e8e19a41a886b305ce0d841ea85d71515007e00f802b11e9024604e80151bea01cc700801f11ea15e4081802b1c51023e05e846c805b387400a8df50aea02740398e0108c624040098120802b01cc700801f11ea0274047802d084641047e5922106fe38a42cd826f23d62cbc5df8de91a1a00543c18e24805b343404880731c020274016885d1c4a12e40478c41014a3d34488826d003237b48298de8812301cc700809d005a18041bf84b91fca023c6208c9319522e6435b86ac805b023c0398e01013a24040168ca9002638a40258fca805b01cc7008021005a3f945e4408f80e6380404e838520861804655890100420dac016c09d003e01cc70084a5096e38a488d82ab01a600b200fc08f001a043c00f8e0a811f0034705857d011e38a4890838e811f01cc0938e00811b10946ac80e51acd022e5e280211abd02262d280e8810f2394712407380e6027203ac2c9241616740af80d902c101ce03a826f1c5201cc152826d1882021c480407380ea01cc2ce80f3010b17bc0c4407380ea37d41378365010a02542ce8e2900e608d462081711ac6021c13680f322ce09cc2b68232810f12ec7a68d0c810b32ac0fb826f1c52167413f80071c4a10948de8d6280ef0804452407581f601ce087801f188204340b2859d020e0dfc2be8a3d00d62f22036cc4100d740e459c40678dfa01c2030c1331fdd00b6009802c80b33f6c038405780123802026c38504a1010e2f78e24807b3d1c1d286710e9900e61ae8e00804b07ec2648d0c803f37d447a8025003e037c00f8181030605ec01c800d04de00048538409067212944c68d5a8073030407082110ade074200fc183188205940c2801f0b3a00e46868b39179240e446e83931c4a37a48d380911c4100e66208039166e2c0409f8b0a80732f2481c837f07260b248448ca8803f380402b801f007240e45cc9043178d00e658080431615007e700805700aa00e44b3803d166e2c042d5801f080a0b2a01ed039179100e602b8600804b23d401280391c0200f47a98e250842056402b8338807b380401e8d63223601341c389671962410c0ac8e22809b2e6485d8bce807b12e47f28097173100e602680be804b23d40068119023a00e470080250a962cdc01090431615009647a811d0072380408c8025022637a2012c8f50232003468680a50072380401e837f070a35840108025195100f64358e14807316740268a3c805709bc0444025805200ac01e80bd032a009401c812f11fe37ba022c4b709722cfc0228b2480a7134c2cf805120d20f0490a404d801215f46fa8009001a15ec712859d00b5012e2118caa802704cc02280131bd5011602285930096014c91d90eb1c4a14d402c8e01014201342028da503fa0182026cb3108420132030c491080a37c202cc0530b2617c42b8923b21d6389426f890f0b8623d407f868a80a70814712800d009601142c98059110e137c1e282a11882014c02dc8dd1c1501660258045040a380471283d9001a159c202853e80a72f0459884a12061013659892211601012e48a8e01009600cc00680450042004c04f820500a602840268d0c80a70084039404da17236ca025c0450042004c006809f0b2648ec87581431c4a088c22b804b12520f340468d0d00c62ca42c58b34808b09c400b81331c0201140198013026637aa022c8f5247607da009c5f91efe01dc15481d70026431c022807105c2160c6dd404580f6004c010814f1c02046c009830b0552431c01090451c4a01dc80881f30b2601146d28dd5115a2f02022c077029e380480881f30bf20aa41b584a50d161a3c8568da9178642b43178dd68027164c02985730aee004c8088fd104b2035c1134013a0223f4412c80530aee164c2b9822705aa0b5c02284570a6a01342dc813303aa027c009404d8b26014c2bb804d20223f4412c8573044e07848e682d5029e17e42e891730776078c1fa80f10c7e0d42029cfd10b2617e480882591232078417480f0809b164c8088fd104b217e415492010d1a1a2c3518227017648ec24440458bf20aa417f84dd026e1a2a013c57506be0eb41a14025810e0182011c38b02e90086022804d00a6009401090fd00b604242828075004614c4033863880430094010804d0d12009c3f5844900b1009e0358639004a009c344406b80a600943448023009a019e2f2831d1211016e0298023009a401c166816680a70094084805309ae) (ReplayFast.packedGroup 6 0x342b3403d9bea0d9401e8047006e0014654403d884600dc8f384b91202004c80881f3166e018c6854037806e00c201cc00d1666329427a8e06806f001400c816b0047008c6554031800e37aa014c005194100960038de48047045c81e820100850086002802c80373a241378ef8801f001c0208583000a0ef411c4007800e37d4006801b1c52005400b800f1bae108c0108fcb1c0100860068015001e005c6eb8423239e0082007c021002e006c714828100460094700800f0bce36ba012c01b1c52005c85d80a0804700347058bc9002e108c010801b1c520a9c8e78e00804300546ee8017003638a470e85ad0b8238946d7857b07bd006e0028cab004238040118025211a006c59b81791c25006e0108e0103ae0274012801b247608140098e2510ba023200dc025013a00840238e010046423459b8dad03f6006a012c0071be9008e04e8007000a012c6fa4021801a382c0038df5000a012c0108daf004a005a010c599000e37d400ed0770311001e0038e25002e07fc59c809d084a006e0318d0c802f00146554007800a32ac0eb8019000e38a410280171b5e014c70e401783ee15e400c80071c52074c7008b39002e0c548608261120202e4686807d2041001e0fb8579000e006c2ca8e010206027200dc65f003238742e08daf003a07cc24a4019802a3772002c0050032006c09880408037001400488f50036001400c807100460084080890080470b8407e8b948037001400c8071034e25bc480802100ce0b8402c8bb28033008c03d40058046377400c801b005200c4002803706fe243c71482431bd500de00d8029188205a40354005800a006c0148169007100c600d802902d2042c00c8dea805300646f58029001a00c4002401b8032001400d8deb001a00c668680cb1c15006e00d802980aa007a00dc8f50052006c6204029801a006447a80291c0200440028023165e2ccc91084051fca106471280450af601fa00dc0291c0200fc002838706d248841e28419011e006a014c01900e600a470e857707be04ac714402982de00141c9806c803300a447a80311c02027400280190bf217bc714824b1c49006601e80311c0202740028023221238740238e291f96092c20c8e25056a084c00c82f3006e2f22023ce0100260814480885d1c4900f60188e01013a0014014803d0c5e23d201ec5ef080a3892018c02911ea027400280310ade0212018d10903ee02740028e1d028216540c44029813a07dc064856b000238940028421005223748828e00805300047128005084200a45e4808b000a0084314402983ee00a470085f5053a081c0738e1c805300340008e25000a10147054005810200146fa40238046020400a4023802a160c01880210066240401184b90c024414330838508320f1423680bd015609b48198f12804700cc0188021002a00a4480802305c231ac7ce8ef31a622d7c3d981230e8607cc26c8e84805307dc01980310042005401182e1005201240b2814720d62d42014c031004200542c18d8f006217d4079830702fa1674327802906fe09b40198023002a0b847f790d30fde0ac43a182131a9500c60188033801a0242018c023002a0b840188033080a092c60c4033806200542c18c0b002a008c17083870c022404023803d00660b941274047854e3cc201ec01505c2160c829803d054e3caa01ec17301e900c60118015007a00c45fc8f9d1dde414c0544031807a00540118583018a00c402381f6806300546448b7b11ce41ac793850d02ca47248b382f50061011e0a083bd12fa244a01ed14f004f240c00a402380820052002c00b004e3404002800b002a15f40fb8f9305e238a423d84d2800b009c47a800505e207da002c00b1c02001400a80230a7e06fc4b9832b062a38a401e8581167a359c0098c41019a388201ecb351abe004c62080cd1c25008e0058e01000a134c00a8ddd002f0cac714801716722f2470e816f0045009e002800b16722f2470a8015027648546ee4005800a23d40fb800b002a009c00b85f11c3a00f4884807a807b01442694027800a00840058e29004e0ed401e4027800a002c0108e29007a009c31084470aea09ec023834d00d242ba01ec8f51202005470e803d00f5011e00580050dee389447a81f7004224047ab804680d3036c00580050dee389471488f503ee008448080150ad615bc1a385d700d2488c7d780478b66134a01ec16b1fed00162be804703ee00142f880f6800b00340fb82f10016011c71280050afa047c0108e290d5601d44bc803d1e8e1eb41a5856f05d601be03791ec80eb003400a822501de356c03a832b1aae376c14180ac80eb00346ad80ef002a374c00a822500ea263c3488de880f7385c6ee40778002389203ac281050a3562039c0711bd5017e0098e28807700b4480800d005600ec77980971e1d00ee00a8583005a3b8c006802b21760242017ce851cf242ec755402d802a002447a801500be01cc1278073002a00ec02f802d005e39e4006802d20a6017c039859d1d4e23747484073802a03740154031802a05c42ce803b02ae06d403a81c90061017e00a802b005a00ec006802f00e6017c03a837f1312410403d405f80be00b2039c02d02e201cc0a48077047607da03bc01502e200b40398149007601dc13282f904ad01de0b28f55002a41ac3414073805a))) (q (q (ReplayFast.packedGroup 5 0xfc00187f70b0e1fd2006c009000300040184007a00648348fb4005800a23d40048df4800b23d400480111c52007c00280570b32002400e400591ea00240088e29000a003400f8009002600840038028804300242118007220a3562002c8f50022003400f8005001200840079043194100860048022801b00140068021003e002471480250e2e37bc65580091c521c5c71291e7211a239443384af166e29fc041835706aa0132012c00900ee17f442e815d1ac1008600489191c51007e0048e29003e00340048005001e32946f285f9102a05540048001010d007e0048e29001a0024012800d00121664000805b1c49004647a80110037002404e4011800a23d4004804b0036015c007801100122f2444d91cf1c390046005801b00ae46f419c840906fe129433783770ad615bc8b780bd002201940f9812502ca054c13681ef00e500460048011003e326200dc00d0012006c00290bb001e32840008def1f95006e0068009004a00340048005000237bc652801b03e60034004815100c6341a00dc00d00120004712801b057648845e1401b801a00140048ca52126382200ac14b0017002c00784d280170034005801b1d7a01ec010800b00362d5c03d8015001223d409a800b0036009c48082a50c863d2c7d74027801a01ec00a826f0036002c6bc800911ea04d4002802b1d6a317c88281151a4e0174356400b80f600bc00a800b005a018401980790206009a019c0150012240447a803908c6441401a803280730054005802d120500ce006800b0af20e62017c03300f5006e03d801b005e02bc00a826f000a161401c803b120201e4015803d21762e0a01ec5f50c6a410c5bb403b8c0212e442e838523ce2c5c5899053163100e6010800504de00e44808b6306022c3a01cc005009e2d7a017c01b001e2d4200dc07b002a002447a800f000a006c050802f005a3a12017c00f000a0cc41b2801505c200bc015401b802a002447a80150042160c7718015026a028400d80050056108c2b7910512023d2c22c401b802a002447a8135003624048728740803700542c28005001223d409a80390042075c050906b0f6605940f9815f034204b411488c500362174882842319ed006e00a8585000a04e400d403984fe09bc002803a806f165487581ce806b160c00cc0190061008e0038de88033006429a8023000a027401b8e1d006a1c2c6fa84a523ce32aa011c0230072027401e8019013a2f248378620807300dc70e40239c02027400b80391c5212dc8f38df48033008c00c403d9c0212e425b805f1201008e0b48005004500e60068037007a38242c9800500823d5c01c89368083) (ReplayFast.packedGroup 2 0x15c2788463081238a425285f109a624041c1820b0552033c32d86bf01a9001e00688f48007006c47a400191ea00240008003000a0cf40fb88f50afa062c4bc80eb056e15bc1a5806e8007005400588f50012001462081f70afa2ce47128f931c5200dc70e86911c2a0cf42f08217000e2f240f981cb02de)) (q (ReplayFast.packedGroup 1 0x2c0fb85f511ea002400380050006000402b8c41024e38a440a8e1d08aa2f22003c8f50012005c47a8009000a001c7128003084a003c0fb857d0002) (ReplayFast.packedGroup 0 0x3c00080710015000600c800f09a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28394 : (runProg 6 (evenMask 217) (s28394,get4 s28394 0) p28394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h55 h57 h67 h99 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u83 := (R u99 (R u67 (R u65 Z130 65) 67) 99)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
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
  have u162 := (R Z3632 u194 194)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u186 := (R Z3842 u194 194)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s28394 := ⟨⟨⟨⟨⟨⟨Z158,Z4912,Z158,Z158⟩,⟨Z1327,(R Z6158 u71 71),Z1327,Z1327⟩,⟨Z2083,Z7017,Z2083,Z2083⟩,⟨Z2959,(R (R (R Z7608 u55 55) u83 83) u119 119),Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5093,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1484,(R Z6430 u83 83),Z1484,Z1484⟩,⟨(R u48 Z2249 48),(R (R Z7160 u71 71) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3151,(R Z7706 u116 116),Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5264,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),(R (R Z6718 u68 68) u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),(R (R Z7314 u75 75) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3460,(R Z7821 u116 116),Z3460,Z3460⟩⟩,⟨⟨Z1126,Z5712,Z1126,Z1126⟩,⟨Z1925,(R Z6881 u68 68),Z1925,Z1925⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7451,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3876⟩⟩,⟨⟨⟨Z289,Z4939,Z289,Z289⟩,⟨Z1356,Z6214,Z1356,Z1356⟩,⟨Z2144,(R Z7045 u71 71),Z2144,Z2144⟩,⟨Z2996,(R Z7625 u83 83),Z2996,Z2996⟩⟩,⟨⟨Z622,Z5144,Z622,Z622⟩,⟨Z1507,(R (R Z6478 u55 55) u119 119),Z1507,Z1507⟩,⟨(R u112 Z2287 112),(R Z7216 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3191,Z7724,Z3191,Z3191⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5306,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1648 96),(R (R (R (R Z6775 u55 55) u68 68) u75 75) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),(R Z7355 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3589,(R Z7840 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z1148,(R Z5962 u68 68),Z1148,Z1148⟩,⟨Z1955,Z6910,Z1955,Z1955⟩,⟨Z2748,(R (R Z7485 u55 55) u119 119),Z2748,Z2748⟩,Z4745⟩⟩,⟨⟨⟨Z356,Z4993,Z356,Z356⟩,⟨(R Z1408 u83 83),(R Z6298 u83 83),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2171,(R (R (R (R Z7103 u55 55) u71 71) u83 83) u119 119),Z2171,Z2171⟩,⟨(R Z3046 u115 115),(R (R Z7648 u55 55) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z677,Z5196,Z677,Z677⟩,⟨(R u32 Z1523 32),Z6566,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2319,Z7241,Z2319,Z2319⟩,⟨Z3260,(R Z7754 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5433,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6818 u68 68),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2457 48),(R (R (R (R Z7384 u55 55) u75 75) u116 116) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3677⟩,⟨⟨(R u32 Z1221 32),Z6046,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1975,(R Z6961 u83 83),Z1975,Z1975⟩,⟨Z2776,(R Z7525 u116 116),Z2776,Z2776⟩,Z4775⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5064,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1450 96),Z6354,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2193,(R Z7134 u71 71),Z2193,Z2193⟩,⟨Z3108,(R Z7675 u116 116),Z3108,Z3108⟩⟩,⟨⟨Z723,Z5239,Z723,Z723⟩,⟨(R u32 Z1573 32),Z6651,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,(R (R Z7274 u55 55) u119 119),Z2342,Z2342⟩,⟨Z3393,(R Z7803 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5470,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u99 Z1846 99),(R Z6860 u68 68),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2480 112),(R Z7418 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3763⟩,⟨⟨Z1281,Z6093,Z1281,Z1281⟩,⟨(R u48 Z2041 48),Z6984,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7577 u83 83),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,Z4817⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4921,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1336,Z6175,Z1336,Z1336⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7022 u116 116),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7613 u83 83),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z568,Z5104,Z568,Z568⟩,⟨Z1489,(R Z6438 u83 83),Z1489,Z1489⟩,⟨(R u48 Z2259 48),(R (R (R Z7167 u55 55) u71 71) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3155,Z7710,Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5272,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),(R Z6750 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7326 u75 75) u83 83) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3465,Z7826,Z3465,Z3465⟩⟩,⟨⟨Z1131,Z5738,Z1131,Z1131⟩,⟨Z1932,(R Z6893 u71 71),Z1932,Z1932⟩,⟨(R u51 Z2634 51),(R Z7468 u116 116),(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4946,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1360,Z6230,Z1360,Z1360⟩,⟨Z2151,(R Z7050 u71 71),Z2151,Z2151⟩,⟨Z3005,(R (R (R Z7629 u55 55) u83 83) u119 119),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5152,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1511,Z6494,Z1511,Z1511⟩,⟨Z2302,(R Z7222 u83 83),Z2302,Z2302⟩,⟨Z3205,(R (R Z7728 u55 55) u119 119),Z3205,Z3205⟩⟩,⟨⟨(R u51 Z945 51),Z5345,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1653 96),(R (R Z6793 u68 68) u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),(R Z7360 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3616,(R (R Z7844 u55 55) u119 119),Z3616,Z3616⟩⟩,⟨⟨Z1162,(R (R Z5978 u68 68) u83 83),Z1162,Z1162⟩,⟨Z1959,Z6916,Z1959,Z1959⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7494 u83 83),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4751⟩⟩,⟨⟨⟨Z378,Z5001,Z378,Z378⟩,⟨(R u32 Z1419 32),Z6318,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2178,(R Z7111 u71 71),Z2178,Z2178⟩,⟨Z3052,Z7660,Z3052,Z3052⟩⟩,⟨⟨Z692,Z5203,Z692,Z692⟩,⟨(R u32 Z1534 32),(R Z6607 u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2329,Z7250,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7758 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z5437,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u99 Z1796 99),(R (R Z6823 u68 68) u116 116),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2462 48),(R (R (R Z7388 u55 55) u75 75) u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3708⟩,⟨⟨(R u96 Z1236 96),Z6058,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1992,(R (R (R Z6967 u55 55) u83 83) u119 119),Z1992,Z1992⟩,⟨Z2780,(R Z7552 u116 116),Z2780,Z2780⟩,Z4799⟩⟩,⟨⟨⟨Z504,Z5068,Z504,Z504⟩,⟨(R u96 Z1457 96),(R Z6378 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2214 u35 35),(R Z7147 u71 71),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7681,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z737,Z5248,Z737,Z737⟩,⟨(R u32 Z1578 32),(R Z6662 u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2346,(R Z7281 u116 116),Z2346,Z2346⟩,⟨Z3399,(R Z7807 u116 116),Z3399,Z3399⟩⟩,⟨⟨Z1101,Z5503,Z1101,Z1101⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R Z6865 u55 55) u68 68) u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2487 112),(R Z7422 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3830⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z6106 u71 71) u75 75),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),Z6989,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R Z7583 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4846⟩⟩⟩,⟨⟨⟨⟨Z247,Z4926,Z247,Z247⟩,⟨Z1342,(R Z6184 u83 83),Z1342,Z1342⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7027 u55 55) u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2985,(R Z7617 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z591,Z5116,Z591,Z591⟩,⟨Z1499,Z6450,Z1499,Z1499⟩,⟨(R u112 Z2273 112),(R Z7171 u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3163,(R (R Z7714 u55 55) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z894,Z5286,Z894,Z894⟩,⟨(R u32 Z1636 32),(R (R Z6758 u68 68) u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),(R (R Z7330 u75 75) u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3528,Z7831,Z3528,Z3528⟩⟩,⟨⟨Z1140,Z5746,Z1140,Z1140⟩,⟨Z1942,(R Z6898 u71 71),Z1942,Z1942⟩,⟨Z2647,(R Z7476 u116 116),Z2647,Z2647⟩,Z3885⟩⟩,⟨⟨⟨Z309,Z4959,Z309,Z309⟩,⟨Z1374,(R Z6254 u75 75),Z1374,Z1374⟩,⟨Z2158,(R (R (R (R Z7064 u55 55) u71 71) u75 75) u119 119),Z2158,Z2158⟩,⟨Z3026,Z7633,Z3026,Z3026⟩⟩,⟨⟨Z660,Z5173,Z660,Z660⟩,⟨Z1515,Z6522,Z1515,Z1515⟩,⟨Z2307,(R Z7226 u83 83),Z2307,Z2307⟩,⟨Z3210,Z7741,Z3210,Z3210⟩⟩,⟨⟨Z990,Z5355,Z990,Z990⟩,⟨Z1712,(R (R Z6808 u68 68) u83 83),Z1712,Z1712⟩,⟨(R u112 Z2431 112),(R (R (R Z7373 u55 55) u75 75) u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3620,(R (R Z7850 u55 55) u119 119),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u119 119),(R Z6002 u68 68),(R (R (R Z1197 u71 71) u83 83) u119 119),(R (R (R Z1197 u71 71) u83 83) u119 119)⟩,⟨Z1966,(R (R (R Z6928 u55 55) u75 75) u119 119),Z1966,Z1966⟩,⟨Z2768,(R Z7498 u83 83),Z2768,Z2768⟩,Z4761⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5030,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u32 Z1426 32),(R Z6326 u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,(R Z7116 u71 71),Z2183,Z2183⟩,⟨Z3077,Z7664,Z3077,Z3077⟩⟩,⟨⟨Z702,Z5213,Z702,Z702⟩,⟨(R u96 Z1548 96),Z6622,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,Z7256,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7764 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5442,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R (R Z6835 u55 55) u68 68) u119 119),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u48 Z2468 48),(R Z7395 u75 75),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3719⟩,⟨⟨(R u96 Z1244 96),Z6073,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u99 Z2004 99),Z6971,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2784,(R (R Z7563 u55 55) u119 119),Z2784,Z2784⟩,Z4803⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5072,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1474,(R Z6402 u83 83),Z1474,Z1474⟩,⟨(R u99 Z2226 99),(R Z7151 u71 71),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3133,Z7686,Z3133,Z3133⟩⟩,⟨⟨Z747,Z5255,Z747,Z747⟩,⟨(R u32 Z1582 32),(R (R Z6674 u55 55) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R (R Z7287 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3437,(R (R Z7813 u55 55) u119 119),Z3437,Z3437⟩⟩,⟨⟨Z1112,Z5592,Z1112,Z1112⟩,⟨Z1905,(R (R Z6871 u68 68) u116 116),Z1905,Z1905⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7434,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3860⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6122 u71 71),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),(R (R Z7591 u83 83) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4869⟩⟩⟩,⟨⟨⟨⟨Z267,Z4932,Z267,Z267⟩,⟨Z1350,Z6201,Z1350,Z1350⟩,⟨Z2136,(R (R Z7033 u55 55) u119 119),Z2136,Z2136⟩,⟨Z2990,(R (R Z7621 u83 83) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R Z614 u75 75),Z5138,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1503,Z6466,Z1503,Z1503⟩,⟨(R u112 Z2280 112),(R Z7189 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3181,(R (R (R Z7719 u55 55) u116 116) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z920,Z5299,Z920,Z920⟩,⟨(R u96 Z1643 96),(R Z6762 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R (R Z7337 u75 75) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3564,(R Z7836 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z1144,Z5923,Z1144,Z1144⟩,⟨Z1950,(R Z6904 u83 83),Z1950,Z1950⟩,⟨(R u113 Z2724 113),Z7481,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4735⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4974,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1383,(R (R (R Z6278 u55 55) u75 75) u119 119),Z1383,Z1383⟩,⟨Z2166,(R Z7083 u71 71),Z2166,Z2166⟩,⟨Z3032,Z7644,Z3032,Z3032⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5185,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1519,(R Z6546 u116 116),Z1519,Z1519⟩,⟨Z2313,(R Z7232 u116 116),Z2313,Z2313⟩,⟨Z3234,(R Z7748 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z999,Z5418,Z999,Z999⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z6814 u55 55) u68 68) u83 83) u119 119),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2435 112),(R Z7378 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3656⟩,⟨⟨(R u32 Z1210 32),(R Z6030 u71 71),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1971,(R (R Z6942 u55 55) u119 119),Z1971,Z1971⟩,⟨Z2772,Z7504,Z2772,Z2772⟩,Z4770⟩⟩,⟨⟨⟨Z472,Z5059,Z472,Z472⟩,⟨(R u96 Z1440 96),Z6338,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2187,(R Z7129 u71 71),Z2187,Z2187⟩,⟨Z3101,(R (R Z7669 u55 55) u119 119),Z3101,Z3101⟩⟩,⟨⟨Z706,Z5224,Z706,Z706⟩,⟨(R u96 Z1558 96),Z6642,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,(R (R Z7268 u55 55) u119 119),Z2338,Z2338⟩,⟨Z3335,Z7798,Z3335,Z3335⟩⟩,⟨⟨Z1077,Z5460,Z1077,Z1077⟩,⟨(R Z1839 u35 35),(R Z6845 u68 68),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2474 112),(R Z7412 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3759⟩,⟨⟨Z1255,(R Z6078 u116 116),Z1255,Z1255⟩,⟨(R u48 Z2032 48),(R (R Z6978 u55 55) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2864 u55 55),(R (R Z7572 u83 83) u116 116),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4808⟩⟩,⟨⟨⟨Z522,Z5083,Z522,Z522⟩,⟨Z1479,(R Z6418 u83 83),Z1479,Z1479⟩,⟨Z2242,(R Z7155 u71 71),Z2242,Z2242⟩,⟨Z3141,(R (R Z7693 u55 55) u119 119),Z3141,Z3141⟩⟩,⟨⟨(R Z774 u71 71),Z5260,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1602 96),(R (R Z6694 u55 55) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z7291,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3454,Z7817,Z3454,Z3454⟩⟩,⟨⟨Z1121,Z5658,Z1121,Z1121⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6875 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2556 113),Z7445,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3864⟩,⟨⟨Z1314,(R Z6142 u71 71),Z1314,Z1314⟩,⟨(R u112 Z2071 112),(R (R Z7012 u55 55) u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2937 113),(R Z7595 u83 83),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4904⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4915,Z159,Z159⟩,⟨Z1330,(R Z6162 u71 71),Z1330,Z1330⟩,⟨Z2084,(R (R Z7018 u55 55) u119 119),Z2084,Z2084⟩,⟨Z2965,(R Z7610 u83 83),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5095,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1485,(R (R (R Z6434 u55 55) u83 83) u119 119),Z1485,Z1485⟩,⟨(R u48 Z2253 48),(R (R Z7161 u71 71) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3152,Z7707,Z3152,Z3152⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5265,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),(R (R Z6725 u68 68) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3462,(R Z7822 u116 116),Z3462,Z3462⟩⟩,⟨⟨Z1127,Z5720,Z1127,Z1127⟩,⟨Z1929,(R Z6883 u68 68),Z1929,Z1929⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7452,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3877⟩⟩,⟨⟨⟨Z293,Z4940,Z293,Z293⟩,⟨Z1357,(R (R Z6218 u55 55) u119 119),Z1357,Z1357⟩,⟨Z2145,(R Z7046 u71 71),Z2145,Z2145⟩,⟨Z2997,(R Z7626 u83 83),Z2997,Z2997⟩⟩,⟨⟨Z628,Z5145,Z628,Z628⟩,⟨Z1508,Z6482,Z1508,Z1508⟩,⟨Z2292,(R Z7217 u83 83),Z2292,Z2292⟩,⟨Z3193,Z7725,Z3193,Z3193⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5313,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),(R (R Z6777 u68 68) u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),(R (R Z7356 u75 75) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3596,(R Z7841 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z1151,(R (R Z5966 u68 68) u75 75),Z1151,Z1151⟩,⟨Z1956,Z6912,Z1956,Z1956⟩,⟨Z2749,Z7486,Z2749,Z2749⟩,Z4746⟩⟩,⟨⟨⟨Z366,Z4996,Z366,Z366⟩,⟨(R Z1409 u75 75),Z6302,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2172,(R (R Z7104 u71 71) u83 83),Z2172,Z2172⟩,⟨(R Z3047 u115 115),Z7649,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z678,Z5197,Z678,Z678⟩,⟨(R u32 Z1531 32),Z6602,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2326,(R Z7242 u116 116),Z2326,Z2326⟩,⟨(R Z3261 u119 119),(R (R (R Z7755 u55 55) u116 116) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u83 83) u116 116),Z5434,(R (R (R Z1038 u68 68) u83 83) u116 116),(R (R (R Z1038 u68 68) u83 83) u116 116)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6819 u68 68),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2458 48),(R (R Z7385 u75 75) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3679⟩,⟨⟨(R u96 Z1229 96),Z6048,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1976,(R Z6964 u83 83),Z1976,Z1976⟩,⟨Z2777,(R (R Z7527 u55 55) u119 119),Z2777,Z2777⟩,Z4779⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5065,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1451 96),Z6358,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2202,(R Z7135 u71 71),Z2202,Z2202⟩,⟨Z3109,(R Z7676 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z724,Z5241,Z724,Z724⟩,⟨(R u32 Z1574 32),(R Z6654 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,(R Z7278 u116 116),Z2343,Z2343⟩,⟨Z3394,(R (R (R Z7804 u55 55) u116 116) u119 119),Z3394,Z3394⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5474,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1870 u68 68) u116 116),(R Z6862 u68 68),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R u112 Z2481 112),(R (R (R Z7419 u55 55) u83 83) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3764⟩,⟨⟨Z1284,Z6094,Z1284,Z1284⟩,⟨(R u48 Z2044 48),Z6985,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z7578 u83 83),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,Z4821⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4922,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1338,Z6178,Z1338,Z1338⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R Z7023 u55 55) u116 116) u119 119),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z7614 u55 55) u83 83) u119 119),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z581,Z5106,Z581,Z581⟩,⟨Z1490,(R Z6441 u83 83),Z1490,Z1490⟩,⟨(R u48 Z2260 48),(R (R (R Z7168 u55 55) u71 71) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3156,Z7711,Z3156,Z3156⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5277,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),(R (R Z6751 u68 68) u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2385 112),(R (R Z7327 u75 75) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3467,(R (R Z7827 u55 55) u119 119),Z3467,Z3467⟩⟩,⟨⟨Z1133,Z5743,Z1133,Z1133⟩,⟨Z1934,(R Z6894 u71 71),Z1934,Z1934⟩,⟨(R u51 Z2638 51),(R (R Z7470 u55 55) u119 119),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4952,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1362,(R (R Z6242 u75 75) u83 83),Z1362,Z1362⟩,⟨Z2153,(R (R Z7054 u71 71) u75 75),Z2153,Z2153⟩,⟨Z3006,(R Z7630 u83 83),Z3006,Z3006⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5158,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1512,Z6502,Z1512,Z1512⟩,⟨Z2304,(R (R (R Z7223 u55 55) u83 83) u119 119),Z2304,Z2304⟩,⟨Z3206,(R (R Z7729 u55 55) u119 119),Z3206,Z3206⟩⟩,⟨⟨(R u51 Z954 51),Z5348,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1655 96),(R Z6796 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),(R Z7370 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3617,(R (R Z7845 u55 55) u119 119),Z3617,Z3617⟩⟩,⟨⟨(R Z1173 u55 55),(R Z5986 u68 68),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1960,(R Z6924 u75 75),Z1960,Z1960⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z7495 u83 83) u116 116),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4754⟩⟩,⟨⟨⟨Z379,Z5007,Z379,Z379⟩,⟨(R u32 Z1420 32),Z6319,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2179,(R (R Z7112 u71 71) u116 116),Z2179,Z2179⟩,⟨Z3054,(R Z7661 u116 116),Z3054,Z3054⟩⟩,⟨⟨Z694,Z5208,Z694,Z694⟩,⟨(R u32 Z1535 32),Z6610,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2330,(R Z7251 u116 116),Z2330,Z2330⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7759 u55 55) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1042,Z5438,Z1042,Z1042⟩,⟨(R u99 (R u67 Z1798 67) 99),(R Z6824 u68 68),(R u99 (R u67 Z1798 67) 99),(R u99 (R u67 Z1798 67) 99)⟩,⟨(R u48 Z2463 48),(R (R (R Z7392 u55 55) u75 75) u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3710⟩,⟨⟨(R u96 Z1238 96),Z6062,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z1998 u35 35) u55 55),(R Z6968 u83 83),(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨Z2781,(R (R (R Z7553 u55 55) u116 116) u119 119),Z2781,Z2781⟩,Z4800⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5069,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1458 96),Z6382,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u99 Z2217 99),(R (R (R Z7148 u55 55) u71 71) u119 119),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7682 u55 55) u119 119),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z738,Z5250,Z738,Z738⟩,⟨(R u32 Z1579 32),(R Z6663 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2347,(R Z7282 u116 116),Z2347,Z2347⟩,⟨Z3433,(R (R Z7808 u55 55) u119 119),Z3433,Z3433⟩⟩,⟨⟨Z1102,Z5524,Z1102,Z1102⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6866 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2507 113),Z7424,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3831⟩,⟨⟨(R Z1302 u81 81),(R Z6110 u71 71),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2050 48),Z6990,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),(R (R (R Z7584 u55 55) u83 83) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨Z261,Z4928,Z261,Z261⟩,⟨Z1343,Z6186,Z1343,Z1343⟩,⟨(R (R Z2133 u73 73) u97 97),Z7030,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2987,(R (R Z7618 u83 83) u116 116),Z2987,Z2987⟩⟩,⟨⟨Z607,Z5122,Z607,Z607⟩,⟨Z1500,Z6454,Z1500,Z1500⟩,⟨(R u112 Z2274 112),(R (R Z7175 u75 75) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3165,Z7715,Z3165,Z3165⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5287,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1638 32),(R Z6759 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2389 112),(R Z7333 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3533,(R (R (R Z7833 u55 55) u116 116) u119 119),Z3533,Z3533⟩⟩,⟨⟨Z1141,Z5879,Z1141,Z1141⟩,⟨Z1943,(R Z6899 u71 71),Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z7477 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3886⟩⟩,⟨⟨⟨Z310,Z4960,Z310,Z310⟩,⟨Z1375,(R Z6261 u75 75),Z1375,Z1375⟩,⟨Z2159,(R Z7075 u71 71),Z2159,Z2159⟩,⟨Z3028,(R Z7637 u116 116),Z3028,Z3028⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5178,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1516,Z6526,Z1516,Z1516⟩,⟨Z2308,Z7228,Z2308,Z2308⟩,⟨Z3211,(R Z7742 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z991,Z5357,Z991,Z991⟩,⟨Z1723,(R (R Z6811 u68 68) u83 83),Z1723,Z1723⟩,⟨(R u112 Z2432 112),(R Z7374 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3652,(R (R Z7851 u55 55) u119 119),Z3652,Z3652⟩⟩,⟨⟨(R (R Z1198 u71 71) u119 119),(R (R Z6006 u68 68) u116 116),(R (R Z1198 u71 71) u119 119),(R (R Z1198 u71 71) u119 119)⟩,⟨Z1968,(R Z6931 u75 75),Z1968,Z1968⟩,⟨Z2769,(R Z7499 u83 83),Z2769,Z2769⟩,Z4763⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5043,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u32 Z1430 32),Z6329,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2184,(R Z7120 u71 71),Z2184,Z2184⟩,⟨Z3078,Z7666,Z3078,Z3078⟩⟩,⟨⟨Z703,Z5217,Z703,Z703⟩,⟨(R u96 Z1549 96),Z6626,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,Z7265,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7765 u55 55) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5454,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1818,(R Z6837 u68 68),Z1818,Z1818⟩,⟨(R u48 Z2471 48),(R Z7396 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3733⟩,⟨⟨(R u96 Z1245 96),Z6074,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u99 Z2014 99),Z6974,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2785,(R Z7567 u83 83),Z2785,Z2785⟩,Z4805⟩⟩,⟨⟨⟨(R Z511 u66 66),Z5075,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1476,(R Z6404 u83 83),Z1476,Z1476⟩,⟨(R u99 Z2229 99),(R (R Z7152 u71 71) u116 116),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3134,Z7690,Z3134,Z3134⟩⟩,⟨⟨Z748,Z5257,Z748,Z748⟩,⟨(R u96 Z1599 96),Z6686,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),(R (R Z7288 u55 55) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3439,(R (R Z7814 u55 55) u119 119),Z3439,Z3439⟩⟩,⟨⟨Z1114,Z5601,Z1114,Z1114⟩,⟨Z1911,(R (R Z6872 u68 68) u116 116),Z1911,Z1911⟩,⟨(R u113 Z2553 113),Z7437,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3861⟩,⟨⟨Z1307,(R Z6126 u71 71),Z1307,Z1307⟩,⟨(R u112 Z2065 112),Z7009,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),(R Z7592 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4878⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4933,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1353,Z6202,Z1353,Z1353⟩,⟨Z2138,Z7034,Z2138,Z2138⟩,⟨Z2991,(R (R Z7622 u83 83) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5139,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨Z1504,(R Z6470 u116 116),Z1504,Z1504⟩,⟨(R u112 Z2281 112),(R Z7202 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3182,(R Z7720 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z927,Z5303,Z927,Z927⟩,⟨(R u96 Z1644 96),(R (R (R Z6766 u68 68) u75 75) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7339 u55 55) u75 75) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3566,(R (R (R Z7837 u55 55) u116 116) u119 119),Z3566,Z3566⟩⟩,⟨⟨Z1145,Z5951,Z1145,Z1145⟩,⟨Z1951,Z6905,Z1951,Z1951⟩,⟨(R u113 Z2725 113),Z7482,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4736⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4979,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1390,(R Z6285 u75 75),Z1390,Z1390⟩,⟨Z2167,(R (R Z7089 u71 71) u116 116),Z2167,Z2167⟩,⟨Z3035,Z7645,Z3035,Z3035⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5186,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),(R Z6547 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2314,Z7235,Z2314,Z2314⟩,⟨(R Z3235 u55 55),Z7749,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1005,Z5422,Z1005,Z1005⟩,⟨Z1749,(R (R Z6815 u68 68) u83 83),Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R (R (R Z7379 u55 55) u75 75) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3660⟩,⟨⟨(R u32 Z1215 32),Z6034,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1972,Z6945,Z1972,Z1972⟩,⟨Z2773,(R Z7506 u116 116),Z2773,Z2773⟩,Z4771⟩⟩,⟨⟨⟨Z475,Z5060,Z475,Z475⟩,⟨(R u96 Z1444 96),Z6342,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2188,(R (R Z7131 u71 71) u116 116),Z2188,Z2188⟩,⟨(R Z3103 u116 116),Z7670,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z714,Z5230,Z714,Z714⟩,⟨(R u96 Z1559 96),Z6646,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,Z7269,Z2339,Z2339⟩,⟨Z3337,(R (R Z7799 u55 55) u119 119),Z3337,Z3337⟩⟩,⟨⟨Z1083,Z5467,Z1083,Z1083⟩,⟨(R Z1840 u35 35),(R Z6847 u68 68),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2476 112),(R Z7415 u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3760⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6082,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2035 48),Z6979,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2865 u55 55),(R Z7573 u83 83),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4809⟩⟩,⟨⟨⟨Z531,Z5086,Z531,Z531⟩,⟨Z1480,(R Z6422 u83 83),Z1480,Z1480⟩,⟨(R u48 Z2243 48),(R Z7157 u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3145,Z7694,Z3145,Z3145⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z5261,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u96 Z1603 96),(R (R Z6695 u55 55) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),(R (R Z7301 u75 75) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3455,(R Z7818 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z1122,Z5684,Z1122,Z1122⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z6878 u55 55) u68 68) u119 119),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2557 113),Z7446,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3873⟩,⟨⟨Z1315,(R (R Z6146 u71 71) u116 116),Z1315,Z1315⟩,⟨(R u112 Z2073 112),Z7014,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2939 113),(R Z7596 u83 83),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4905⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4916,Z160,Z160⟩,⟨Z1333,(R Z6166 u71 71),Z1333,Z1333⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7020,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7611 u83 83),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z565,Z5097,Z565,Z565⟩,⟨Z1486,(R (R (R Z6435 u55 55) u83 83) u119 119),Z1486,Z1486⟩,⟨(R u48 Z2254 48),(R (R Z7162 u71 71) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3153,(R (R Z7708 u55 55) u119 119),Z3153,Z3153⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5266,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),(R (R (R Z6742 u68 68) u71 71) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),(R (R Z7322 u75 75) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3463,(R (R Z7823 u55 55) u119 119),Z3463,Z3463⟩⟩,⟨⟨Z1128,Z5727,Z1128,Z1128⟩,⟨Z1930,(R Z6887 u71 71),Z1930,Z1930⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7463,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4942,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1358,Z6222,Z1358,Z1358⟩,⟨Z2146,(R (R Z7047 u71 71) u116 116),Z2146,Z2146⟩,⟨Z2999,(R (R (R Z7627 u55 55) u83 83) u119 119),Z2999,Z2999⟩⟩,⟨⟨Z634,Z5146,Z634,Z634⟩,⟨Z1509,Z6486,Z1509,Z1509⟩,⟨Z2295,(R Z7220 u83 83),Z2295,Z2295⟩,⟨Z3194,Z7726,Z3194,Z3194⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5314,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),(R (R Z6780 u68 68) u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),(R Z7357 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3614,(R Z7842 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z1154,(R Z5970 u68 68),Z1154,Z1154⟩,⟨Z1957,(R (R Z6913 u55 55) u119 119),Z1957,Z1957⟩,⟨Z2754,(R Z7491 u83 83),Z2754,Z2754⟩,Z4747⟩⟩,⟨⟨⟨Z374,Z4998,Z374,Z374⟩,⟨(R (R Z1411 u75 75) u83 83),Z6306,(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨Z2176,(R Z7107 u71 71),Z2176,Z2176⟩,⟨(R Z3049 u115 115),Z7650,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z679,Z5198,Z679,Z679⟩,⟨(R u32 Z1532 32),(R Z6605 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2327,(R (R Z7244 u55 55) u119 119),Z2327,Z2327⟩,⟨(R Z3262 u119 119),(R Z7756 u116 116),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u83 83) u116 116),Z5435,(R (R (R Z1039 u68 68) u83 83) u116 116),(R (R (R Z1039 u68 68) u83 83) u116 116)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6821 u68 68),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2459 48),(R (R Z7386 u75 75) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3680⟩,⟨⟨(R u96 Z1232 96),(R Z6050 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1977,(R (R Z6965 u83 83) u116 116),Z1977,Z1977⟩,⟨Z2778,(R Z7540 u116 116),Z2778,Z2778⟩,Z4787⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5066,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1452 96),Z6370,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2205,(R Z7136 u71 71),Z2205,Z2205⟩,⟨Z3115,(R Z7677 u116 116),Z3115,Z3115⟩⟩,⟨⟨Z735,Z5242,Z735,Z735⟩,⟨(R u32 Z1575 32),(R (R (R Z6658 u55 55) u116 116) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,(R (R (R Z7279 u55 55) u116 116) u119 119),Z2344,Z2344⟩,⟨Z3395,(R Z7805 u116 116),Z3395,Z3395⟩⟩,⟨⟨Z1095,Z5499,Z1095,Z1095⟩,⟨Z1871,(R (R Z6863 u68 68) u116 116),Z1871,Z1871⟩,⟨(R u112 Z2483 112),(R Z7420 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3826⟩,⟨⟨Z1287,Z6098,Z1287,Z1287⟩,⟨(R u48 Z2045 48),(R Z6986 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7581 u83 83),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z4839⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4923,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1339,Z6180,Z1339,Z1339⟩,⟨Z2110,(R Z7024 u116 116),Z2110,Z2110⟩,⟨Z2978,(R Z7615 u83 83),Z2978,Z2978⟩⟩,⟨⟨Z588,Z5107,Z588,Z588⟩,⟨Z1497,(R Z6442 u83 83),Z1497,Z1497⟩,⟨(R u48 Z2261 48),(R (R (R Z7169 u55 55) u71 71) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3157,(R Z7712 u116 116),Z3157,Z3157⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5278,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1632 32),(R Z6754 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),(R (R (R (R Z7328 u55 55) u75 75) u83 83) u119 119),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3510,(R (R Z7828 u55 55) u119 119),Z3510,Z3510⟩⟩,⟨⟨Z1137,Z5744,Z1137,Z1137⟩,⟨Z1937,(R Z6896 u71 71),Z1937,Z1937⟩,⟨Z2645,(R Z7474 u116 116),Z2645,Z2645⟩,Z3882⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4953,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1363,(R Z6246 u75 75),Z1363,Z1363⟩,⟨Z2154,(R (R Z7060 u71 71) u75 75),Z2154,Z2154⟩,⟨Z3009,(R Z7631 u83 83),Z3009,Z3009⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5160,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1513,Z6506,Z1513,Z1513⟩,⟨Z2305,(R Z7224 u83 83),Z2305,Z2305⟩,⟨Z3207,Z7730,Z3207,Z3207⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5349,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1657 96),(R (R Z6800 u68 68) u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2429 112),(R (R Z7371 u75 75) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3618,Z7846,Z3618,Z3618⟩⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R Z5990 u68 68),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1962,(R Z6925 u75 75),Z1962,Z1962⟩,⟨Z2763,(R Z7496 u83 83),Z2763,Z2763⟩,Z4757⟩⟩,⟨⟨⟨Z395,Z5022,Z395,Z395⟩,⟨(R u32 Z1424 32),Z6322,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2180,(R Z7113 u71 71),Z2180,Z2180⟩,⟨Z3073,Z7662,Z3073,Z3073⟩⟩,⟨⟨Z695,Z5209,Z695,Z695⟩,⟨(R u96 Z1546 96),(R (R Z6614 u55 55) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2332,Z7252,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7760,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1044,Z5439,Z1044,Z1044⟩,⟨(R u99 (R u67 Z1800 67) 99),(R Z6826 u68 68),(R u99 (R u67 Z1800 67) 99),(R u99 (R u67 Z1800 67) 99)⟩,⟨(R u48 Z2466 48),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3715⟩,⟨⟨(R u96 Z1241 96),Z6063,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1999 u35 35),(R Z6969 u83 83),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2782,(R Z7554 u116 116),Z2782,Z2782⟩,Z4801⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5070,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1466,(R (R Z6386 u55 55) u119 119),Z1466,Z1466⟩,⟨Z2218,(R Z7149 u71 71),Z2218,Z2218⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R Z7683 u55 55) u119 119),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z739,Z5253,Z739,Z739⟩,⟨(R u32 Z1580 32),(R Z6666 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,(R (R Z7283 u55 55) u119 119),Z2348,Z2348⟩,⟨Z3434,Z7810,Z3434,Z3434⟩⟩,⟨⟨Z1103,Z5537,Z1103,Z1103⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6869 u68 68) u116 116),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2508 113),Z7429,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3832⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6114 u71 71),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),Z6991,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),(R Z7586 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4859⟩⟩⟩,⟨⟨⟨⟨Z262,Z4929,Z262,Z262⟩,⟨Z1347,Z6188,Z1347,Z1347⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7031 u55 55) u119 119),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2988,(R (R (R (R Z7619 u55 55) u83 83) u116 116) u119 119),Z2988,Z2988⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5127,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨Z1501,Z6462,Z1501,Z1501⟩,⟨(R u112 Z2275 112),(R (R (R Z7184 u55 55) u75 75) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3179,Z7716,Z3179,Z3179⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5293,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1640 32),(R (R (R Z6760 u55 55) u68 68) u119 119),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2401,(R Z7335 u75 75),Z2401,Z2401⟩,⟨Z3534,(R Z7834 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z1142,Z5887,Z1142,Z1142⟩,⟨Z1944,(R Z6900 u71 71),Z1944,Z1944⟩,⟨(R u113 Z2713 113),(R Z7478 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4733⟩⟩,⟨⟨⟨Z320,Z4961,Z320,Z320⟩,⟨Z1376,(R (R Z6270 u75 75) u116 116),Z1376,Z1376⟩,⟨Z2162,(R (R (R Z7078 u55 55) u71 71) u119 119),Z2162,Z2162⟩,⟨Z3029,Z7638,Z3029,Z3029⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5183,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1517,Z6530,Z1517,Z1517⟩,⟨Z2310,Z7230,Z2310,Z2310⟩,⟨Z3223,(R (R Z7744 u55 55) u119 119),Z3223,Z3223⟩⟩,⟨⟨Z992,Z5360,Z992,Z992⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R Z6812 u68 68) u83 83) u116 116),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2433 112),(R Z7376 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3653,Z7852,Z3653,Z3653⟩⟩,⟨⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R Z6010 u68 68),(R (R (R Z1199 u71 71) u83 83) u119 119),(R (R (R Z1199 u71 71) u83 83) u119 119)⟩,⟨Z1969,Z6934,Z1969,Z1969⟩,⟨Z2770,Z7501,Z2770,Z2770⟩,Z4768⟩⟩,⟨⟨⟨Z459,Z5057,Z459,Z459⟩,⟨(R u32 Z1431 32),Z6330,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2185,(R (R (R Z7124 u55 55) u71 71) u119 119),Z2185,Z2185⟩,⟨Z3081,(R Z7667 u116 116),Z3081,Z3081⟩⟩,⟨⟨Z704,Z5222,Z704,Z704⟩,⟨(R u96 Z1556 96),Z6634,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2336,(R Z7266 u116 116),Z2336,Z2336⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7767,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5455,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1833,(R (R Z6842 u68 68) u116 116),Z1833,Z1833⟩,⟨(R u112 Z2472 112),(R (R Z7407 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3735⟩,⟨⟨(R u96 Z1247 96),Z6075,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2027 u71 71) u119 119),Z6975,(R (R Z2027 u71 71) u119 119),(R (R Z2027 u71 71) u119 119)⟩,⟨Z2786,(R Z7568 u83 83),Z2786,Z2786⟩,Z4806⟩⟩,⟨⟨⟨Z518,Z5076,Z518,Z518⟩,⟨Z1477,(R Z6406 u83 83),Z1477,Z1477⟩,⟨(R u99 Z2232 99),(R Z7153 u71 71),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3137,(R Z7691 u116 116),Z3137,Z3137⟩⟩,⟨⟨Z749,Z5258,Z749,Z749⟩,⟨(R u96 Z1600 96),(R (R Z6690 u55 55) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),(R (R Z7289 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3451,Z7815,Z3451,Z3451⟩⟩,⟨⟨Z1115,Z5603,Z1115,Z1115⟩,⟨(R Z1918 u97 97),(R (R Z6873 u68 68) u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2554 113),Z7439,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3862⟩,⟨⟨Z1311,(R Z6130 u71 71),Z1311,Z1311⟩,⟨(R u112 Z2067 112),(R Z7010 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2934 113),(R (R (R Z7593 u55 55) u83 83) u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4899⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4936,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1354,Z6206,Z1354,Z1354⟩,⟨Z2139,Z7035,Z2139,Z2139⟩,⟨Z2993,(R (R (R Z7623 u55 55) u83 83) u119 119),Z2993,Z2993⟩⟩,⟨⟨Z618,Z5141,Z618,Z618⟩,⟨Z1505,Z6474,Z1505,Z1505⟩,⟨(R u112 Z2285 112),(R Z7209 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3184,(R Z7722 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5304,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),(R (R Z6767 u68 68) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R (R Z7347 u75 75) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3568,(R (R (R Z7838 u55 55) u116 116) u119 119),Z3568,Z3568⟩⟩,⟨⟨Z1146,(R Z5954 u68 68),Z1146,Z1146⟩,⟨Z1953,Z6907,Z1953,Z1953⟩,⟨(R u113 Z2726 113),(R (R Z7483 u55 55) u119 119),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4739⟩⟩,⟨⟨⟨Z353,Z4985,Z353,Z353⟩,⟨Z1399,(R Z6290 u75 75),Z1399,Z1399⟩,⟨Z2169,(R Z7090 u71 71),Z2169,Z2169⟩,⟨Z3037,(R Z7646 u116 116),Z3037,Z3037⟩⟩,⟨⟨Z671,Z5193,Z671,Z671⟩,⟨(R u32 Z1521 32),Z6550,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2315,Z7238,Z2315,Z2315⟩,⟨(R Z3236 u55 55),(R (R Z7750 u55 55) u119 119),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1015,Z5431,Z1015,Z1015⟩,⟨Z1750,(R (R Z6816 u68 68) u83 83),Z1750,Z1750⟩,⟨(R u112 Z2437 112),(R Z7382 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3672⟩,⟨⟨(R u32 Z1218 32),(R Z6038 u75 75),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1973,Z6956,Z1973,Z1973⟩,⟨Z2774,(R (R Z7508 u55 55) u119 119),Z2774,Z2774⟩,Z4772⟩⟩,⟨⟨⟨Z478,Z5061,Z478,Z478⟩,⟨(R u96 Z1445 96),Z6346,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2189,(R Z7132 u71 71),Z2189,Z2189⟩,⟨(R Z3104 u116 116),(R Z7673 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z720,Z5235,Z720,Z720⟩,⟨(R u96 Z1560 96),Z6649,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2340,(R Z7272 u116 116),Z2340,Z2340⟩,⟨Z3339,Z7800,Z3339,Z3339⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5468,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1843 u35 35),(R (R Z6857 u68 68) u116 116),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2477 112),(R Z7416 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3761⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R Z6086 u55 55) u119 119),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2038 48),Z6981,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2866,(R (R (R Z7574 u55 55) u83 83) u119 119),Z2866,Z2866⟩,Z4810⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5089,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1482,(R (R Z6426 u83 83) u116 116),Z1482,Z1482⟩,⟨(R u48 Z2247 48),(R (R Z7158 u71 71) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,Z7696,Z3147,Z3147⟩⟩,⟨⟨Z777,Z5262,Z777,Z777⟩,⟨(R u96 Z1604 96),(R (R Z6698 u55 55) u119 119),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z7303 u55 55) u75 75) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3456,(R (R (R Z7819 u55 55) u116 116) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z1124,Z5694,Z1124,Z1124⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R Z6879 u55 55) u68 68) u119 119),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2558 113),(R Z7447 u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3874⟩,⟨⟨Z1316,(R Z6150 u71 71),Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z7015,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,(R Z7605 u83 83),Z2946,Z2946⟩,Z4907⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4920,Z161,Z161⟩,⟨Z1335,Z6174,Z1335,Z1335⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7021,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7612 u83 83) u116 116),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z567,Z5100,Z567,Z567⟩,⟨Z1488,(R (R (R Z6436 u55 55) u83 83) u119 119),Z1488,Z1488⟩,⟨(R u48 Z2255 48),(R (R (R Z7163 u55 55) u71 71) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3154,Z7709,Z3154,Z3154⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5267,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1627 32),(R (R (R (R Z6744 u55 55) u68 68) u71 71) u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2377 112),(R (R Z7325 u75 75) u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3464,Z7824,Z3464,Z3464⟩⟩,⟨⟨Z1129,Z5733,Z1129,Z1129⟩,⟨Z1931,(R Z6889 u71 71),Z1931,Z1931⟩,⟨(R u51 Z2633 51),(R (R Z7464 u55 55) u119 119),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4943,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1359,Z6226,Z1359,Z1359⟩,⟨Z2150,(R (R (R Z7049 u55 55) u71 71) u119 119),Z2150,Z2150⟩,⟨(R u51 Z3004 51),(R (R (R Z7628 u55 55) u83 83) u119 119),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5147,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1510,Z6490,Z1510,Z1510⟩,⟨Z2301,(R (R Z7221 u83 83) u116 116),Z2301,Z2301⟩,⟨Z3202,(R (R Z7727 u55 55) u119 119),Z3202,Z3202⟩⟩,⟨⟨(R u51 Z943 51),Z5340,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1652 96),(R Z6792 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7358 u55 55) u75 75) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3615,(R (R Z7843 u55 55) u119 119),Z3615,Z3615⟩⟩,⟨⟨Z1160,(R Z5974 u68 68),Z1160,Z1160⟩,⟨Z1958,Z6914,Z1958,Z1958⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7493 u83 83),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4749⟩⟩,⟨⟨⟨Z377,Z4999,Z377,Z377⟩,⟨(R u32 Z1418 32),Z6310,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2177,(R Z7110 u71 71),Z2177,Z2177⟩,⟨(R Z3051 u115 115),Z7651,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z680,Z5202,Z680,Z680⟩,⟨(R u32 Z1533 32),(R Z6606 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2328,Z7245,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7757 u116 116),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u83 83) u116 116),Z5436,(R (R (R Z1040 u68 68) u83 83) u116 116),(R (R (R Z1040 u68 68) u83 83) u116 116)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6822 u68 68),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2461 48),(R (R Z7387 u75 75) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3684⟩,⟨⟨(R u96 Z1235 96),Z6054,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1981,(R Z6966 u83 83),Z1981,Z1981⟩,⟨Z2779,(R (R Z7542 u55 55) u119 119),Z2779,Z2779⟩,Z4790⟩⟩,⟨⟨⟨Z501,Z5067,Z501,Z501⟩,⟨(R u96 Z1456 96),Z6374,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2210 u35 35),(R (R Z7146 u71 71) u116 116),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3121,(R (R Z7678 u55 55) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z736,Z5247,Z736,Z736⟩,⟨(R u32 Z1576 32),(R (R (R Z6660 u55 55) u116 116) u119 119),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,(R Z7280 u116 116),Z2345,Z2345⟩,⟨Z3397,(R Z7806 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z1098,Z5501,Z1098,Z1098⟩,⟨Z1873,(R Z6864 u68 68),Z1873,Z1873⟩,⟨(R u112 Z2485 112),(R Z7421 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3829⟩,⟨⟨Z1293,(R Z6102 u71 71),Z1293,Z1293⟩,⟨(R u48 Z2047 48),(R (R Z6988 u55 55) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2892 u116 116),(R (R Z7582 u83 83) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4844⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4924,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1341,(R Z6182 u83 83),Z1341,Z1341⟩,⟨(R Z2130 u97 97),(R Z7026 u116 116),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2984,(R Z7616 u83 83),Z2984,Z2984⟩⟩,⟨⟨Z590,Z5110,Z590,Z590⟩,⟨Z1498,(R Z6446 u83 83),Z1498,Z1498⟩,⟨(R u112 Z2269 112),(R Z7170 u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,Z7713,Z3158,Z3158⟩⟩,⟨⟨Z883,Z5280,Z883,Z883⟩,⟨(R u32 Z1633 32),(R Z6756 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),(R (R Z7329 u75 75) u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3512,(R (R Z7829 u55 55) u119 119),Z3512,Z3512⟩⟩,⟨⟨Z1138,Z5745,Z1138,Z1138⟩,⟨Z1941,(R (R (R Z6897 u55 55) u71 71) u119 119),Z1941,Z1941⟩,⟨Z2646,(R (R (R Z7475 u55 55) u116 116) u119 119),Z2646,Z2646⟩,Z3884⟩⟩,⟨⟨⟨Z308,Z4955,Z308,Z308⟩,⟨Z1371,(R Z6250 u75 75),Z1371,Z1371⟩,⟨Z2156,(R (R (R Z7062 u71 71) u75 75) u116 116),Z2156,Z2156⟩,⟨Z3018,(R Z7632 u83 83),Z3018,Z3018⟩⟩,⟨⟨Z654,Z5167,Z654,Z654⟩,⟨Z1514,(R Z6510 u116 116),Z1514,Z1514⟩,⟨Z2306,(R Z7225 u83 83),Z2306,Z2306⟩,⟨Z3208,Z7731,Z3208,Z3208⟩⟩,⟨⟨Z989,Z5353,Z989,Z989⟩,⟨(R u96 Z1658 96),(R (R Z6807 u68 68) u83 83),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2430 112),(R Z7372 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3619,(R (R Z7849 u55 55) u119 119),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1196 u83 83) u119 119),(R Z5998 u68 68),(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨Z1963,(R Z6927 u75 75),Z1963,Z1963⟩,⟨Z2764,(R (R (R Z7497 u55 55) u83 83) u119 119),Z2764,Z2764⟩,Z4760⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5025,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u32 Z1425 32),Z6324,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2182,(R (R (R Z7114 u55 55) u71 71) u119 119),Z2182,Z2182⟩,⟨Z3075,(R (R Z7663 u55 55) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z697,Z5211,Z697,Z697⟩,⟨(R u96 Z1547 96),Z6618,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2333,(R (R Z7253 u55 55) u119 119),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7763 u55 55) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5440,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u99 (R u67 Z1809 67) 99),(R (R Z6833 u68 68) u116 116),(R u99 (R u67 Z1809 67) 99),(R u99 (R u67 Z1809 67) 99)⟩,⟨(R u48 Z2467 48),(R (R (R Z7394 u55 55) u75 75) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3716⟩,⟨⟨(R u96 Z1242 96),Z6070,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2002 u35 35) u55 55),(R Z6970 u83 83),(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨Z2783,(R (R Z7562 u55 55) u119 119),Z2783,Z2783⟩,Z4802⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5071,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1472,Z6398,Z1472,Z1472⟩,⟨(R u99 Z2223 99),(R Z7150 u71 71),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3132,(R (R Z7684 u55 55) u119 119),Z3132,Z3132⟩⟩,⟨⟨Z740,Z5254,Z740,Z740⟩,⟨(R u32 Z1581 32),(R Z6670 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z7284,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3436,(R (R Z7812 u55 55) u119 119),Z3436,Z3436⟩⟩,⟨⟨Z1105,Z5561,Z1105,Z1105⟩,⟨Z1899,(R (R (R (R Z6870 u55 55) u68 68) u116 116) u119 119),Z1899,Z1899⟩,⟨(R u113 Z2515 113),(R (R Z7430 u55 55) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3859⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z6118 u71 71) u83 83),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),(R Z6995 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2928 113),(R Z7590 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4868⟩⟩⟩,⟨⟨⟨⟨Z263,Z4931,Z263,Z263⟩,⟨Z1349,Z6190,Z1349,Z1349⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7032 u55 55) u119 119),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2989,(R (R Z7620 u83 83) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R (R Z613 u68 68) u75 75),Z5133,(R (R Z613 u68 68) u75 75),(R (R Z613 u68 68) u75 75)⟩,⟨Z1502,Z6463,Z1502,Z1502⟩,⟨(R u112 Z2279 112),(R Z7186 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3180,(R Z7718 u116 116),Z3180,Z3180⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5298,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1642 32),(R Z6761 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z7336 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3540,(R Z7835 u116 116),Z3540,Z3540⟩⟩,⟨⟨Z1143,Z5907,Z1143,Z1143⟩,⟨Z1948,Z6903,Z1948,Z1948⟩,⟨(R u113 Z2714 113),(R (R Z7479 u55 55) u119 119),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4734⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4971,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1380,(R (R Z6272 u75 75) u116 116),Z1380,Z1380⟩,⟨Z2164,(R (R Z7082 u71 71) u83 83),Z2164,Z2164⟩,⟨Z3031,(R (R Z7639 u55 55) u119 119),Z3031,Z3031⟩⟩,⟨⟨(R Z668 u69 69),Z5184,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1518,Z6538,Z1518,Z1518⟩,⟨Z2312,Z7231,Z2312,Z2312⟩,⟨(R Z3233 u55 55),Z7747,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z993,Z5368,Z993,Z993⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6813 u68 68) u83 83),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2434 112),(R (R Z7377 u75 75) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3654⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z6014 u55 55) u68 68) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119),(R (R (R Z1200 u71 71) u83 83) u119 119)⟩,⟨Z1970,Z6935,Z1970,Z1970⟩,⟨Z2771,Z7502,Z2771,Z2771⟩,Z4769⟩⟩,⟨⟨⟨Z471,Z5058,Z471,Z471⟩,⟨(R u32 Z1432 32),(R (R Z6334 u55 55) u119 119),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2186,(R Z7126 u71 71),Z2186,Z2186⟩,⟨Z3082,Z7668,Z3082,Z3082⟩⟩,⟨⟨Z705,Z5223,Z705,Z705⟩,⟨(R u96 Z1557 96),(R (R Z6638 u55 55) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2337,Z7267,Z2337,Z2337⟩,⟨Z3333,(R Z7797 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z1070,Z5459,Z1070,Z1070⟩,⟨Z1834,(R (R (R Z6844 u55 55) u68 68) u119 119),Z1834,Z1834⟩,⟨(R u112 Z2473 112),(R Z7411 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3758⟩,⟨⟨Z1254,Z6076,Z1254,Z1254⟩,⟨Z2030,(R Z6976 u116 116),Z2030,Z2030⟩,⟨(R Z2861 u55 55),(R Z7571 u83 83),(R Z2861 u55 55),(R Z2861 u55 55)⟩,Z4807⟩⟩,⟨⟨⟨Z519,Z5077,Z519,Z519⟩,⟨Z1478,(R Z6410 u83 83),Z1478,Z1478⟩,⟨(R Z2238 u75 75),(R (R (R Z7154 u55 55) u71 71) u119 119),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3139,Z7692,Z3139,Z3139⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z5259,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u96 Z1601 96),(R (R Z6693 u55 55) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z7290,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3452,Z7816,Z3452,Z3452⟩⟩,⟨⟨Z1119,Z5621,Z1119,Z1119⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z6874 u55 55) u68 68) u119 119),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2555 113),(R (R Z7440 u55 55) u119 119),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3863⟩,⟨⟨Z1312,(R Z6138 u71 71),Z1312,Z1312⟩,⟨(R u112 Z2070 112),Z7011,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R Z7594 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4901⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4937,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1355,(R Z6210 u116 116),Z1355,Z1355⟩,⟨Z2142,Z7036,Z2142,Z2142⟩,⟨Z2994,(R Z7624 u83 83),Z2994,Z2994⟩⟩,⟨⟨Z621,Z5143,Z621,Z621⟩,⟨Z1506,(R (R Z6477 u55 55) u119 119),Z1506,Z1506⟩,⟨(R u112 Z2286 112),Z7210,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3189,(R (R Z7723 u55 55) u119 119),Z3189,Z3189⟩⟩,⟨⟨(R Z931 u81 81),Z5305,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1646 96),(R (R (R Z6773 u68 68) u75 75) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7349 u55 55) u75 75) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3572,(R (R (R Z7839 u55 55) u116 116) u119 119),Z3572,Z3572⟩⟩,⟨⟨Z1147,(R (R Z5958 u68 68) u71 71),Z1147,Z1147⟩,⟨Z1954,Z6909,Z1954,Z1954⟩,⟨Z2734,(R (R Z7484 u55 55) u119 119),Z2734,Z2734⟩,Z4742⟩⟩,⟨⟨⟨Z354,Z4992,Z354,Z354⟩,⟨(R (R Z1407 u75 75) u83 83),Z6294,(R (R Z1407 u75 75) u83 83),(R (R Z1407 u75 75) u83 83)⟩,⟨Z2170,(R (R (R Z7091 u55 55) u71 71) u119 119),Z2170,Z2170⟩,⟨Z3044,Z7647,Z3044,Z3044⟩⟩,⟨⟨Z676,Z5194,Z676,Z676⟩,⟨(R u32 Z1522 32),(R (R Z6554 u55 55) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2318,Z7240,Z2318,Z2318⟩,⟨Z3249,Z7753,Z3249,Z3249⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5432,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1755,(R (R Z6817 u68 68) u83 83),Z1755,Z1755⟩,⟨(R u48 Z2456 48),(R (R Z7383 u75 75) u116 116),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3675⟩,⟨⟨(R u32 Z1219 32),Z6042,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1974,(R Z6960 u83 83),Z1974,Z1974⟩,⟨Z2775,(R Z7516 u116 116),Z2775,Z2775⟩,Z4773⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5062,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1446 96),(R Z6350 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2192,(R (R (R Z7133 u55 55) u71 71) u119 119),Z2192,Z2192⟩,⟨Z3105,(R (R (R Z7674 u55 55) u116 116) u119 119),Z3105,Z3105⟩⟩,⟨⟨Z721,Z5236,Z721,Z721⟩,⟨(R u96 Z1561 96),Z6650,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,Z7273,Z2341,Z2341⟩,⟨Z3392,Z7802,Z3392,Z3392⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5469,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u99 Z1845 99),(R (R (R Z6859 u55 55) u68 68) u119 119),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2478 112),(R (R Z7417 u83 83) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3762⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z6090,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2039 48),Z6982,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2882,(R Z7576 u83 83),Z2882,Z2882⟩,Z4814⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5091,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1483,(R Z6429 u83 83),Z1483,Z1483⟩,⟨(R u48 Z2248 48),(R (R (R (R Z7159 u55 55) u71 71) u116 116) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3150,Z7705,Z3150,Z3150⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5263,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),(R Z6714 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),(R Z7308 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3458,(R Z7820 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z1125,Z5695,Z1125,Z1125⟩,⟨Z1924,(R (R (R Z6880 u55 55) u68 68) u119 119),Z1924,Z1924⟩,⟨(R Z2574 u116 116),(R (R Z7449 u55 55) u119 119),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3875⟩,⟨⟨Z1317,(R (R (R Z6154 u55 55) u71 71) u119 119),Z1317,Z1317⟩,⟨(R u112 Z2076 112),(R Z7016 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2958,(R (R Z7606 u83 83) u116 116),Z2958,Z2958⟩,Z4910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28394 ok28394)
