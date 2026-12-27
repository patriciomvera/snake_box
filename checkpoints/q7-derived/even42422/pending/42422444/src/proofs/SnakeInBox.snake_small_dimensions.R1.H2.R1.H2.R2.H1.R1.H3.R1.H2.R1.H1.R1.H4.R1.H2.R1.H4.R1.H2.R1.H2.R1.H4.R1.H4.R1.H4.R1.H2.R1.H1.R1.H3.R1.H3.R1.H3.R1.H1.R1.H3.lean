import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s16941 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1062960570922008650) (lf 1106053) (lf 1106053)) (lf 16577454263) (lf 16712130793) (lf 6051225691885624573972)) (node (lf 13892968607) (lf 7896134315035445444742) (lf 3178857) (lf 1071939182874443798)) (node (lf 1302559) (lf 117112082825364) (lf 8707601867903835865096) (lf 891802894360690724)) (node (lf 103915460059301) (lf 9150634525732254580904) (lf 9076491715581447454732) (lf 7305793452179133595690))) (node (node (node (lf 11208302727) (lf 1108000965242306642) (lf 11208302727) (lf 11208302727)) (lf 12685107355) (lf 3178761) (lf 7748515297854340235284)) (node (lf 1243022086335823893) (lf 128106595131529) (lf 7822320286348798918672) (lf 765696607235948570)) (node (lf 1026915284316102788) (lf 1761481) (lf 9076563770976462258184) (lf 1044925281691566116)) (node (lf 1433647) (lf 9298240007368016167116) (lf 7453232280287582666764) (lf 945849388021465130))) (node (node (lf 92918464454789) (lf 12819325111) (lf 3227941) (lf 1071938083362816020)) (node (lf 1252047979033116695) (lf 130305886871693) (lf 9298239969427482083368) (lf 1062934182240288794)) (node (lf 26940786663433) (lf 12987084340327048937504) (lf 1044909888126124040) (lf 765703203903062054)) (node (lf 11879702701) (lf 1076488969238724782) (lf 7748515293456293724172) (lf 909834885056249924))) (node (node (lf 86321394720901) (lf 1728707) (lf 3342661) (lf 765694407810039830)) (node (lf 2080612379) (lf 1728595) (lf 7453151213295266594824) (lf 7748398213060121411620)) (node (lf 8560118009301034107016) (lf 16577798375) (lf 666609718852222988) (lf 8560235097389424853030)) (node (lf 11363716799950966136852) (lf 8389599349) (lf 8781596011980690964492) (lf 945864781184254022)))) (node (node (node (node (lf 10000343173) (lf 1107996567195795530) (lf 10000343173) (lf 10000343173)) (lf 105015642742935) (lf 8523849851) (lf 8781388850795878055956)) (node (lf 113261375897744) (lf 1646665) (lf 3244397) (lf 7748371185964799000602)) (node (lf 104464276209814) (lf 65426781003799) (lf 738665113867026440) (lf 909817292467552292)) (node (lf 130303739125901) (lf 15906726091) (lf 7231862344203410636812) (lf 882798993640816682))) (node (node (node (lf 1630343) (lf 127551537053800) (lf 1630343) (lf 1630343)) (lf 855787295844155546) (lf 3375377) (lf 891794098267668500)) (node (lf 99516339626117) (lf 129207314784459) (lf 756688308737998872) (lf 8560181047596826542106)) (node (lf 161631296618535) (lf 2040021) (lf 882780301943144456) (lf 1071946879053185060)) (node (lf 11879702699) (lf 9298226494919463764140) (lf 9076545758776975998988) (lf 1044928579823796266))) (node (node (lf 7379454317793767399558) (lf 12819292319) (lf 3211559) (lf 6051225692985136201750)) (node (lf 963857191877664902) (lf 129756131000460) (lf 5534653800828964536328) (lf 1107970178648277018)) (node (lf 128104447402149) (lf 1925351) (lf 1062924287038291976) (lf 8707745999584586399782)) (node (lf 11879686313) (lf 132507192107185) (lf 7748524300655548481548) (lf 945863682075279428))) (node (node (lf 774704907479523460) (lf 178126521466949) (lf 3260743) (lf 882787998524538902)) (node (lf 120409073901723) (lf 119860996235458) (lf 675614718681071624) (lf 765702104391434276)) (node (lf 102266259734699) (lf 16040911047) (lf 7231799293808627335180) (lf 9076743931454231822374)) (node (lf 12685058197) (lf 66528305913909) (lf 1044912087149379596) (lf 1062958371496099910)))) (node (node (node (node (lf 11074117765) (lf 1062964968565866578) (lf 11074117765) (lf 11074117765)) (lf 12416639145) (lf 2072764) (lf 747678910191550484)) (node (lf 10035389090458612408332) (lf 57729259970569) (lf 3449251) (lf 9076536759274302636058)) (node (lf 160531650773029) (lf 16577650899) (lf 747672312719130632) (lf 8707809048879858073636)) (node (lf 130303739076749) (lf 15772246187) (lf 8560027917512914272268) (lf 891806192492920874))) (node (node (node (lf 1122313) (lf 1108015258893467756) (lf 1122313) (lf 1122313)) (lf 12685107357) (lf 3293461) (lf 8707809040083765051412)) (node (lf 954862087250813060) (lf 1053962173398212802) (lf 927825094578389016) (lf 909811795312066586)) (node (lf 127005875314855) (lf 2039961) (lf 909801899304763400) (lf 90168141709348)) (node (lf 11745452199) (lf 62129856700463) (lf 7748398199865981878284) (lf 9076861027243566923818))) (node (node (lf 614413) (lf 1564849) (lf 3359023) (lf 9076536757075279380502)) (node (lf 1253401) (lf 131405532717255) (lf 7231754255613330292744) (lf 7231871364596804927524)) (node (lf 97318121808009) (lf 15906709733) (lf 1107960283312078856) (lf 7748524314949199642662)) (node (lf 16174686377) (lf 132507124957360) (lf 891789700221157388) (lf 1062957272387125316))) (node (node (lf 918828892453707908) (lf 7822338331541218279556) (lf 3539285) (lf 9076707893861119770646)) (node (lf 119859250970779) (lf 46734814781461) (lf 693629117190586376) (lf 8781532974780047196196)) (node (lf 1417261) (lf 15503777959) (lf 675616918106980364) (lf 1044926381203193894)) (node (lf 1499191) (lf 7986667575) (lf 9076861010750892507148) (lf 945866980207509578)))) (node (node (node (node (lf 13221798021) (lf 9076870056433054236754) (lf 13221798021) (lf 13221798021)) (lf 16711622837) (lf 3350935) (lf 765693308298412052)) (node (lf 97316510998665) (lf 15638012103) (lf 963877532305375248) (lf 747682208726433818)) (node (lf 99517145063557) (lf 135804116164759) (lf 7453250292487068925960) (lf 945846089889234980)) (node (lf 8707655931444491223180) (lf 1639371844329504812) (lf 738667312890281996) (lf 909820591002435626))) (node (node (node (lf 1188972293469110281) (lf 135248118464628) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 16980091061) (lf 3293463) (lf 1044916485195890708)) (node (lf 47832447000599) (lf 59928551710733) (lf 7379472340983537303592) (lf 945840592331096090)) (node (lf 1035927981531652230) (lf 14698561690) (lf 945830696323792904) (lf 7453250308979743342630)) (node (lf 16040583343) (lf 132507191861423) (lf 9076563773175485513740) (lf 1107978974741299242))) (node (node (lf 1155085) (lf 104466222612656) (lf 3350935) (lf 747680009300525078)) (node (lf 101715094446217) (lf 130855776895174) (lf 8707493781512778776584) (lf 747687706284572708)) (node (lf 6789194545579406164104) (lf 15906676901) (lf 7453151215494289850380) (lf 7748542329347709157414)) (node (lf 1523892) (lf 958547) (lf 9076707888363561631756) (lf 909835984165224518))) (node (node (lf 13892968593) (lf 1630279) (lf 3318163) (lf 945838392905187350)) (node (lf 86321998758028) (lf 14295916741) (lf 7305649318299359805448) (lf 7748524313849688014884)) (node (lf 59926403915789) (lf 1621361843598065704) (lf 7231817308207136849932) (lf 1071947978967466022)) (node (lf 12416639127) (lf 1117028512710705334) (lf 1071933685316304908) (lf 9076843030437243453514))))) (node (node (node (node (node (lf 1597575) (lf 1071967770176766026) (lf 1597575) (lf 1597575)) (lf 12282290327) (lf 136905775456441) (lf 8559982885914686996500)) (node (lf 95668115996806) (lf 8486430125394151096454) (lf 3211625) (lf 1107967979625021462)) (node (lf 10671579287) (lf 1761367) (lf 8781388844198808289288) (lf 7748542328248197529636)) (node (lf 95119232770189) (lf 9150666052579047833768) (lf 693631316616495116) (lf 7453367404769078444074))) (node (node (node (lf 13355786375) (lf 1062977063193772136) (lf 13355786375) (lf 13355786375)) (lf 12819325099) (lf 3211529) (lf 882786898610257940)) (node (lf 1243039680132481045) (lf 1044945627757707400) (lf 7379400274593406222360) (lf 882790197145141274)) (node (lf 1026919682362613892) (lf 2040023) (lf 765686711631298568) (lf 1062939679798427684)) (node (lf 61026049810471) (lf 9298240007368016167084) (lf 7748380185467472363532) (lf 9076743933653255077930))) (node (node (lf 110510650499205) (lf 12819325103) (lf 3309861) (lf 1107966880113393684)) (node (lf 87421443301511) (lf 130305886822541) (lf 918828890439909420) (lf 1062934182642941978)) (node (lf 57727112241161) (lf 1892581) (lf 1044909888528777224) (lf 9076563787469136674854)) (node (lf 11879702697) (lf 1974385) (lf 882782500563746828) (lf 8781596042767016542276))) (node (node (lf 95117487743109) (lf 1613893) (lf 3162439) (lf 9076563778673043652630)) (node (lf 102815008792731) (lf 5839167571) (lf 666607519426314248) (lf 8560054952304818077732)) (node (lf 1400875) (lf 15638257863) (lf 5682272791614206427148) (lf 8707809049979369701414)) (node (lf 12416622757) (lf 8121131093) (lf 945832895347048460) (lf 945864781586907206)))) (node (node (node (node (lf 11074084997) (lf 1044950570056351826) (lf 11074084997) (lf 11074084997)) (lf 9076653869361651826838) (lf 69827377979451) (lf 9076536755975767752724)) (node (lf 113261375897734) (lf 57729259987013) (lf 3244399) (lf 8560027925209495666714)) (node (lf 270361) (lf 65426780905495) (lf 6272640657369000624136) (lf 9076707901557701165092)) (node (lf 97318390243469) (lf 15906726059) (lf 7305649320498383061004) (lf 8560181056392919564330))) (node (node (node (lf 11208417415) (lf 1071986461874438252) (lf 11208417415) (lf 11208417415)) (lf 4094074925) (lf 3457297) (lf 909808496374530068)) (node (lf 810733705035423876) (lf 981897982156300482) (lf 7600896311467144855576) (lf 891797396399898650)) (node (lf 161631833489447) (lf 1745049) (lf 891787500795248648) (lf 9076870031144286797860)) (node (lf 131403519221931) (lf 9298240007367613317292) (lf 747674512145039372) (lf 9076843012845057409066))) (node (node (lf 7379454317793767399556) (lf 12819226783) (lf 3260711) (lf 693636813771980822)) (node (lf 963870386419859607) (lf 1695823) (lf 5682227753418909384712) (lf 84670583570458)) (node (lf 128104984289447) (lf 1892547) (lf 9076870015751124008968) (lf 882796794214907942)) (node (lf 11879686289) (lf 132507192074417) (lf 8707754992490189996044) (lf 1044942873474957380))) (node (node (lf 918820095555379332) (lf 125908377215173) (lf 3293511) (lf 891795197376643094)) (node (lf 102265185861787) (lf 119861130453186) (lf 675614719083724808) (lf 9076563786369625047076)) (node (lf 128654538801323) (lf 16040911015) (lf 7748308127873434304524) (lf 945847189400862758)) (node (lf 12148056213) (lf 2023543) (lf 9076842996352382992396) (lf 1107994367904088134)))) (node (node (node (node (lf 13221601413) (lf 9076861049233799479378) (lf 13221601413) (lf 13221601413)) (lf 12416639129) (lf 16980476092) (lf 7305676346494193844244)) (node (lf 9731940489) (lf 13490512069) (lf 3187075) (lf 738675009471676442)) (node (lf 160532187643941) (lf 14430134423) (lf 747672313121783816) (lf 8781596025174830497828)) (node (lf 130304812884109) (lf 1071986469458493610) (lf 8781388846397831544844) (lf 9076689890457726533674))) (node (node (node (lf 22541666230281) (lf 1108016358136643694) (lf 22541666230281) (lf 22541666230281)) (lf 16980091067) (lf 3326229) (lf 8781596016378737475604)) (node (lf 954862087519248516) (lf 1679437) (lf 7379454319987958022172) (lf 8560235090792355086362)) (node (lf 819750800968704134) (lf 1117010369560772760) (lf 9076707886164538376200) (lf 1107975676474867748)) (node (lf 12819226795) (lf 69826438094895) (lf 8560054939110678544396) (lf 1062942978735964202))) (node (node (lf 352283) (lf 1548473) (lf 3506485) (lf 738672810448420886)) (node (lf 13745439023113) (lf 13893198023) (lf 7305541231908302716936) (lf 7748380198661611896868)) (node (lf 128104984289445) (lf 15638241477) (lf 5682263784414951669772) (lf 891803993469665318)) (node (lf 16174686353) (lf 132506990739632) (lf 7748542315054057996300) (lf 1107993268392460356))) (node (node (lf 10671497351) (lf 8412634141899923931268) (lf 3424599) (lf 909809596288811030)) (node (lf 86322065875085) (lf 51132995510293) (lf 693629117593239560) (lf 882795694703280164)) (node (lf 24741897609229) (lf 9076870068535266164902) (lf 6051225687487578062860) (lf 1062940779310055462)) (node (lf 65424633159703) (lf 136356019618006) (lf 1062926486061547532) (lf 9076743951245441122378)))) (node (node (node (node (lf 7231862348606289805445) (lf 1071972168223277138) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12416524441) (lf 3482023) (lf 9076563777573532024852)) (node (lf 96766755176584) (lf 13490512009) (lf 963877534318641198) (lf 8707628899397204787226)) (node (lf 99517413499013) (lf 135804116066455) (lf 7748398197666958622728) (lf 8781695104366632828964)) (node (lf 8707709976289488486540) (lf 1639378441399271468) (lf 6272640659568023879692) (lf 9076707904856236048426))) (node (node (lf 1188989885655154697) (lf 12684992669) (lf 3326231) (lf 1044916485598543892)) (node (lf 47832447049751) (lf 59928551661581) (lf 9298059825442386935848) (lf 1044919783730774042)) (node (lf 1384489) (lf 14698496154) (lf 9076743914961557405704) (lf 7748398214159633039398)) (node (lf 8781505959783715651750) (lf 1080995317913796814) (lf 765688910654554124) (lf 93466676592682))) (node (node (lf 1946296333) (lf 1614019) (lf 3178821) (lf 9076545764274534137878)) (node (lf 12416393353) (lf 5436465229) (lf 630578722407284744) (lf 7231889378995314442276)) (node (lf 8560081976655523119240) (lf 15369543845) (lf 7748299120674179547148) (lf 909818391979180070)) (node (lf 1523894) (lf 1007735) (lf 909804098730672140) (lf 9076707920249398837318))) (node (node (lf 11745353863) (lf 179225630408775) (lf 3440993) (lf 945838393307840534)) (node (lf 103364630364308) (lf 14295916693) (lf 7453223270889304653832) (lf 8707755005684329529380)) (node (lf 97318390292645) (lf 9150666052579048063176) (lf 7748326142271943819276) (lf 1107976775718043686)) (node (lf 16577405111) (lf 135805122822326) (lf 1107962482066882572) (lf 1044946172412493898))))) (node (node (node (node (node (lf 13020217476) (lf 1107996566927343690) (lf 13020217476) (lf 13020217476)) (lf 16577388711) (lf 16712130745) (lf 693635714260353044)) (node (lf 113260302041222) (lf 8486466154191170060422) (lf 3309929) (lf 82471560314902)) (node (lf 12819095707) (lf 65426781003847) (lf 738665113464373256) (lf 8707773020082839044132)) (node (lf 130303739125925) (lf 9150666052578913616040) (lf 6125057699778824273932) (lf 8560172049193664806954))) (node (node (node (lf 1237127) (lf 9076861061328427384936) (lf 1237127) (lf 1237127)) (lf 12819325083) (lf 3293449) (lf 882786899012911124)) (node (lf 99516339658901) (lf 1663051) (lf 7379409281792660979736) (lf 9076680874462378754074)) (node (lf 1026919682631049348) (lf 1761433) (lf 7748515291257270468616) (lf 9076861023945032040484)) (node (lf 11142328850567662002214) (lf 8855504637150434525356) (lf 8560036924712169029644) (lf 945849388424118314))) (node (node (lf 6198790635083801870468) (lf 12819325087) (lf 3326245) (lf 81372048687124)) (node (lf 100615985504407) (lf 129756131049668) (lf 945838393777602582) (lf 1071941381495046170)) (node (lf 57727112224777) (lf 1925349) (lf 1062924286635638792) (lf 765703204305715238)) (node (lf 11879702673) (lf 62129856946281) (lf 9076680866765797359628) (lf 945863681672626244))) (node (node (lf 112709673787525) (lf 178125984563269) (lf 3211591) (lf 765694408212693014)) (node (lf 120407194837147) (lf 120410953392339) (lf 666607519828967432) (lf 8707628904894762926116)) (node (lf 3154485291) (lf 15638257831) (lf 6051207673089068548108) (lf 8781596026274342125606)) (node (lf 12416622741) (lf 8121131061) (lf 9076743917160580661260) (lf 1044943972986585158)))) (node (node (node (node (lf 13221568645) (lf 1044950570459005010) (lf 13221568645) (lf 13221568645)) (lf 3825655833) (lf 68727732084845) (lf 738671710936793108)) (node (lf 1187857) (lf 40136939708425) (lf 3285391) (lf 8781388854094412939290)) (node (lf 270353) (lf 12618104422856248672278) (lf 7748380183268449107976) (lf 909817292870205476)) (node (lf 130304007577741) (lf 16040943819) (lf 7453223273088327909388) (lf 8707755008982864412714))) (node (node (node (lf 13355901063) (lf 1108015258625015916) (lf 13355901063) (lf 13355901063)) (lf 12685107381) (lf 3522833) (lf 9076707892761608142868)) (node (lf 954848893111279748) (lf 1053955576194228418) (lf 7822320290746845429784) (lf 891797396802551834)) (node (lf 161631833538599) (lf 2040009) (lf 891787501197901832) (lf 1071946879455838244)) (node (lf 11879702695) (lf 1957999) (lf 7231889365801174908940) (lf 1044928580226449450))) (node (node (lf 221197) (lf 1564861) (lf 3309863) (lf 693636814174634006)) (node (lf 963870386017198214) (lf 61028197556295) (lf 6051162634893771505672) (lf 1107970178916728858)) (node (lf 101716168335497) (lf 1925315) (lf 1107960283043627016) (lf 9076680881059448520742)) (node (lf 16174686381) (lf 132507124990184) (lf 891789699818504204) (lf 1044942873877610564))) (node (node (lf 918828891648401540) (lf 117111478853765) (lf 3342663) (lf 891795197779296278)) (node (lf 119857371906203) (lf 1744981) (lf 7305604282303086018568) (lf 765702104794087460)) (node (lf 128655344107691) (lf 16577781959) (lf 8707538819708075819020) (lf 8707908129171172032550)) (node (lf 103915996881045) (lf 66528440148023) (lf 1044912087552032780) (lf 108859839381574)))) (node (node (node (node (lf 11074183301) (lf 1062964968968519762) (lf 11074183301) (lf 11074183301)) (lf 12416622761) (lf 69827243729007) (lf 7748398204264028389396)) (node (lf 11879456909) (lf 128106595147973) (lf 3219847) (lf 8707610884998695272474)) (node (lf 160532187676709) (lf 135804116164807) (lf 7231889363602151653384) (lf 945846089486581796)) (node (lf 6936768500368374268044) (lf 1941613) (lf 738667312487628812) (lf 891806192895574058))) (node (node (node (lf 40134926016521) (lf 130850071937134) (lf 40134926016521) (lf 40134926016521)) (lf 12685058221) (lf 3211543) (lf 945837293393559572)) (node (lf 1237015) (lf 59928551710789) (lf 7379454321087469649950) (lf 945840591928442906)) (node (lf 1035923583082487942) (lf 120410684874907) (lf 909801899707416584) (lf 7231889380094826070054)) (node (lf 16040452267) (lf 1648386740299874350) (lf 8781415867995595816972) (lf 1071950177588068394))) (node (node (lf 614427) (lf 1548465) (lf 3473719) (lf 7305658333195195957270)) (node (lf 84122774184073) (lf 16040714443) (lf 7748263089678137262088) (lf 747687705881919524)) (node (lf 101716168319113) (lf 15638241445) (lf 6051198665889813790732) (lf 9076689888258703278118)) (node (lf 12550856885) (lf 974965) (lf 8560199054298754662412) (lf 107760327753796))) (node (node (lf 13892722823) (lf 8412670170696942895236) (lf 3490135) (lf 8707809041183276679190)) (node (lf 103914386186389) (lf 64327135043605) (lf 6272631650169745866760) (lf 9076680879959936892964)) (node (lf 59926403964965) (lf 1908841) (lf 6125012663782550487052) (lf 1062940779712708646)) (node (lf 11437512784544570728470) (lf 136356019617974) (lf 1071933684913651724) (lf 945866980610162762)))) (node (node (node (node (lf 1122439) (lf 1108000964973854802) (lf 1122439) (lf 1122439)) (lf 16711622825) (lf 3514795) (lf 765693308701065236)) (node (lf 1220629) (lf 128106595147913) (lf 963877534855512118) (lf 765696606833295386)) (node (lf 810742502202318980) (lf 1108003719927611542) (lf 8560054936911655288840) (lf 1044925281288912932)) (node (lf 8707709974640019669132) (lf 132507057823917) (lf 7231871351402665394188) (lf 909820591405088810))) (node (node (lf 1188989886728896521) (lf 16980091053) (lf 3178789) (lf 1062930883705405460)) (node (lf 1252030385236410391) (lf 130305886871749) (lf 900812292907139112) (lf 9076843004048964386842)) (node (lf 22542605918217) (lf 6241820749) (lf 945830696726446088) (lf 8560054953404329705510)) (node (lf 3288719377) (lf 1080995317913796782) (lf 7305793435686459179020) (lf 1107978975009751082))) (node (node (lf 3020038157) (lf 1630403) (lf 3195205) (lf 747680009703178262)) (node (lf 828746454143238280) (lf 5436465169) (lf 630578722809937928) (lf 7305676355290286866468)) (node (lf 8560118005452542083208) (lf 1062977070777794724) (lf 8707529812508821061644) (lf 9076707902657212792870)) (node (lf 1482805) (lf 974931) (lf 8560235083095773691916) (lf 909835984567877702))) (node (node (lf 13892837511) (lf 179226167279687) (lf 3473761) (lf 1044917584707518486)) (node (lf 103364630364300) (lf 117112149942421) (lf 7748371176069194350600) (lf 8781541981979301953572)) (node (lf 97318390292621) (lf 9150666052579048063144) (lf 8559982881516640485388) (lf 91267653337126)) (node (lf 12819292327) (lf 2039929) (lf 76974002176012) (lf 1062960570519355466))))) (node (node (node (node (node (lf 9463472261) (lf 111058862637130) (lf 9463472261) (lf 9463472261)) (lf 16577388695) (lf 16712016057) (lf 693635714663006228)) (node (lf 113261375783046) (lf 8486466157489704943750) (lf 3342697) (lf 1107967979893473302)) (node (lf 12819095703) (lf 47834326425623) (lf 9076536749378697986056) (lf 8781559996377811468324)) (node (lf 130304812884139) (lf 16040960235) (lf 6272631652368769122316) (lf 882798993238163498))) (node (node (node (lf 1368199) (lf 1062977063596425320) (lf 1368199) (lf 1368199)) (lf 12550758555) (lf 3326217) (lf 891794097865015316)) (node (lf 117110136316053) (lf 120410416455883) (lf 7379454317788934766616) (lf 882790197547794458)) (node (lf 1368103) (lf 1745097) (lf 882780301540491272) (lf 1062939680201080868)) (node (lf 97318524510375) (lf 9298240007368015970476) (lf 747674511742386188) (lf 8707908131370195288106))) (node (node (lf 7379454313395251101828) (lf 12819292335) (lf 3162407) (lf 1107966880381845524)) (node (lf 819742003801809030) (lf 1062962225558880396) (lf 115457378910290) (lf 1071941381897699354)) (node (lf 97318121824421) (lf 1876163) (lf 9076861008551869251592) (lf 7748515307749944885286)) (node (lf 16174686383) (lf 132507192107241) (lf 882782500966400012) (lf 9076743947946906239044))) (node (node (lf 112711552868493) (lf 178126521434181) (lf 3227975) (lf 7748515298953851863062)) (node (lf 120409073885339) (lf 117661972979906) (lf 6051207670890045292552) (lf 8781415881189735350308)) (node (lf 129205167038635) (lf 16577847527) (lf 6124994649384040972300) (lf 945847188998209574)) (node (lf 12685058213) (lf 7852433461) (lf 945832895749701644) (lf 1044943973389238342)))) (node (node (node (node (lf 10000375941) (lf 8781713144053909782610) (lf 10000375941) (lf 10000375941)) (lf 12416639157) (lf 2072812) (lf 747678909788897300)) (node (lf 10035244966473436856328) (lf 57729259986953) (lf 3252619) (lf 738675009069023258)) (node (lf 1351717) (lf 14430134471) (lf 8781397851398063046664) (lf 8560235096289913225252)) (node (lf 103915460010125) (lf 16040943787) (lf 7748371178268217606156) (lf 8781541985277836836906))) (node (node (node (lf 13356032135) (lf 129750560309356) (lf 13356032135) (lf 13356032135)) (lf 12685107373) (lf 3195157) (lf 909808496777183252)) (node (lf 954862087519273109) (lf 1053962173263995074) (lf 9298086838244058185752) (lf 909811794909413402)) (node (lf 100617059377319) (lf 1646745) (lf 8560199052099731406856) (lf 1107975676206415908)) (node (lf 105015105904807) (lf 69826572574767) (lf 7305676342096147333132) (lf 1062942978333311018))) (node (node (lf 352269) (lf 1564857) (lf 3326247) (lf 8781388851895389683734)) (node (lf 963870386419851398) (lf 61029271330887) (lf 6272523563778688778248) (lf 6272640672762163413028)) (node (lf 128104447402121) (lf 128658297356482) (lf 74774978920456) (lf 882796794617561126)) (node (lf 11879653521) (lf 132507124990128) (lf 9076689873965052117004) (lf 1062957271984472132))) (node (node (lf 918828892453732493) (lf 8412670172896167502018) (lf 3490133) (lf 909809595886157846)) (node (lf 119859250954395) (lf 64327135158341) (lf 8559982879317617229832) (lf 7748515306650433257508)) (node (lf 128655344124075) (lf 16577781927) (lf 675616917704327180) (lf 1044926380800540710)) (node (lf 846777897163456660) (lf 8523800663) (lf 1062926485658894348) (lf 1107994368172539974)))) (node (node (node (node (lf 13221666949) (lf 1071972167820623954) (lf 13221666949) (lf 13221666949)) (lf 12416622745) (lf 3187075) (lf 8560054943508725055508)) (node (lf 11879456905) (lf 110514274869385) (lf 3383707) (lf 747682208323780634)) (node (lf 99517413531813) (lf 118211661586583) (lf 7305676339897124077576) (lf 9076743930354720194596)) (node (lf 8707709976289488486564) (lf 62129722466349) (lf 9076536751577721241612) (lf 7748542331546732412970))) (node (node (node (lf 40134926082057) (lf 1108016358405095534) (lf 40134926082057) (lf 40134926082057)) (lf 12685058205) (lf 3277079) (lf 945837293796212756)) (node (lf 30238650343447) (lf 42336231399437) (lf 7822176178857304195102) (lf 9076743924857162055706)) (node (lf 1035927981128999046) (lf 14698561738) (lf 8781596009781667708936) (lf 7305676356389798494246)) (node (lf 16040452263) (lf 132507192058031) (lf 765688910251900940) (lf 1071950177990721578))) (node (node (lf 614443) (lf 1515697) (lf 3522871) (lf 7748380190965030502422)) (node (lf 10268893321) (lf 16040714439) (lf 8559919828922833928200) (lf 9076545771971115532324)) (node (lf 128105521160357) (lf 15906676933) (lf 7231790286609372577804) (lf 891803993872318502)) (node (lf 1491124) (lf 1007733) (lf 909804098328018956) (lf 1107993268660912196))) (node (node (lf 13892837521) (lf 8412670172895966150788) (lf 3539287) (lf 8781596017478249103382)) (node (lf 103914386186381) (lf 12544308438262509879316) (lf 7231862342004387381256) (lf 882795695105933348)) (node (lf 59926403964941) (lf 1621357445551554600) (lf 6272586616372495335436) (lf 1071947978564812838)) (node (lf 12416639143) (lf 136356019486902) (lf 9076870017950147264524) (lf 1044946172009840714)))) (node (node (node (node (lf 10134560903) (lf 115456909148242) (lf 10134560903) (lf 10134560903)) (lf 12685107371) (lf 3547567) (lf 7453367392674450538516)) (node (lf 46732801155093) (lf 15638012101) (lf 7822104113566684741648) (lf 9076563780872066908186)) (node (lf 1026919682631073957) (lf 1761493) (lf 765686711228645384) (lf 9076843009546522525732)) (node (lf 8707709976289488437388) (lf 132507057627309) (lf 7305658327697637818380) (lf 8560235099588448108586))) (node (node (lf 1188989886728962057) (lf 4228309039) (lf 3195173) (lf 1062930884108058644)) (node (lf 1252047979033067543) (lf 112713566560397) (lf 9298113868637915480104) (lf 1044919784133427226)) (node (lf 57727112241189) (lf 6376054863) (lf 8707908112678497615880) (lf 8707628905994274553894)) (node (lf 3288702993) (lf 8855513644349823500462) (lf 7453367388276404027404) (lf 909834884653596740))) (node (node (lf 5167521805) (lf 1663171) (lf 3293509) (lf 7748398205363540017174)) (node (lf 1269787) (lf 5436448785) (lf 6272559592575707807752) (lf 7453250307880231714852)) (node (lf 8560118009301034123400) (lf 16040927463) (lf 666609718449569804) (lf 909818392381833254)) (node (lf 64324987297813) (lf 1007699) (lf 8707809035685718540300) (lf 8781596043866528170054))) (node (node (lf 13892968583) (lf 179226167328839) (lf 3514795) (lf 1062931983217033238)) (node (lf 103364630315148) (lf 14295802005) (lf 8560027915313891016712) (lf 891802893958037540)) (node (lf 130304007577771) (lf 8855486620552901755048) (lf 693631316213841932) (lf 1107976775986495526)) (node (lf 12819292311) (lf 66528440393833) (lf 1107962482335334412) (lf 9076861044835752968266))))))
set_option maxRecDepth 524288 in
private def p16941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe444c7816b048626c60e18258935f049410a8120935b002c0aa81229357060c00888d3042a04924d4c2eb134f0c7c1744983805e260a4d2c99f0079268e18d80cc93430fd419183fa933f109c230499d851a09920a6c021029a04ca48fc371123d266e069803e933305bc117816a932f10ec05f418983122394037806d0462039c00780fa932b05ac1208993842226324c8c16f131a05aa4c7c39102d926360e4822f04b1262e17a8266829305241b28380920704f40948903088d26261d18239847210421dcc3b9038e0f424c3c28b06ee09ec4c2c46b0909260e1b882829303030413f843b887611b24bfc24501d204221f6c44908ca09f41f6812a847708ec07d497d86320b9a4bdc39102de05ac11781cb033d248e15e892292f3050c1bc894f025525de00780aa920b0b0c482497582d6090c0b643c786be0f1c1df497387a20f340e3897182fe05aa4b7c16b026a04e40bf821104b125b615982cb055922b6456826692d70b4c1584969803204824b3c30b03e6113a4b2c13b0251258e22f826692c30bbc133495f81e601c24aec00f01e602ca4adc01d092d256609e844e92af0afc15648d38306234a4aac01d1099254e09f812892a3077c089494f8832121a4a6c1f103ba075a4a5c387069d252612e8846928f0e2c1a749458716249a44fc89f04c9250e169892c928304fc095493f80460a1245cc023117124f61c5818902d524ee12e802308ad24e60758061010524de1538336926b09ec499c42708d924c6013884c925f003412d8840925b0e2416082ac9257008409a48df8516237a494c8a304f5237e46f827a924f0d641a7492583de0762491c389055903e607c80fd046e02c2490c23101f9247e0178138923b071404d491b83d6076248cc303122f0bb4173491586be0d3a489c1090115244611a81c104b10da61b48282921f07341e7490d864a031a485c28d09dd242610a815e91f70c0c14242a1854223ea483c353052a09ca482c01304e5240e42588fc9203025403448ff878a0dda0a5c14b026923f609e811091f7003443b48f986c60a5414248f784b60d4c1a748f5851e09f2276c29109d911fe1ad847e91e7051c09a48f1856a099243ac17509211256146827c89270ad4178826889230514088448f836e04d2244c1a107860efa23fc019024911e607980ee88eb085443a408f821a023a048c10d0121116623f84748877116421d443388b210ca213c459084d10e623c8438886311e4218442588f21092239c49108e5120e2478488890312542414423892a108a23dc49309010d0623d8340909b096c4264275803209d2466c25b119909de12d8276916b096c45a4117842a045a43bc25b10ed09ce12d8272855b097c156427184b609c2173c26105cd09be12d826e850b0974142428184ba0a02141c25d05050ba613082e885d7098417542b184be0ac2155c25f05550abe12f82ae91df040c04248ed80520a1a078c10301e1125e130800488a3125c22848eb88ca10fa474c22702dd239e12f82b101d2022a472c38b031205b2471c8a304f923860d8802702712296452827a91bf228c13248dd83e2075a45ec25f1179236e147844e909f002442748d9861609fa42ac02110a9235e0a1812a89170cd4158446790ae04b21dac3b504fd033e01280ce876b119c20a848f09160ed2253c0d3094d033e08180ce91ab0094081808a91a7004409048d186960d0c009827280970a2c13240498096000402448cf83fe076c12280c6919b0d5c139427786ae09da465c0091081113e227812a91930d841fa48c7836205ba462c20303ad230e00b800487570eac13348c1801e02c245fc011000922f61c8834e907b097441e48bb86aa11be1b0834e84eb0d6c13a4457800e001220ec41d08dd107e20f845688fb0d04048841b08f910ae00780048837106c21548b784b622da45cc009000922de1ab88b5802e09da459c89b04cd22c64568264915f09a4456c89b022510b620f842c915709941d5c89b02210e9e0138004870b0eac1a283a687070e141a183829153002c42048a784fa229613388a388b6118a450c269113f11842228114913b217c095489b8886117e23c845e9133089c0ed489786d20a1a44ac03d10b7111c210c4930841113e227885b04f9045e0e4811702b10a1e12e8286912703cc0f748918462223e1208258911b085c10981d691170d5409148898382066a443c24703b522160c78124910705640b083650271220612d827490ff092412281da90fb045c0b0487b842a08440eb4879871a0d3a21ac495086921de1a98274835f06bc0b74875846a072412c487386b20d6c1624871842602aa385c70b10df0f54384448d891a075a436c38f10d70d9c1a7486984be0e44158486784ba0c54175486384c2218a432c1910249218e17e82e8891b16540f5855e8897112c21bc48d086d215e42b827a88d711e423548618252044c42fc84b088d106620c844e90bb113c13f885b883211b242cc00b0241215e235847908992156006800490a700540024851801a2102222c419088910f612f8013057e09da20bc417087a0452427c01f0009213600980049097124c21e48498126007404348478052001222dc49308b5211601280049087001c1a68841803a001241fc2b504d1119624a8464907b0c5c1754449892a112241dc2cd04fd) (ReplayFast.packedGroup 6 0x3ac12481da8233051c08c4ac98212020a561c19f071605ba08cc17b15860d241a28118958f00ac1018132958b089c0b44ac382f6069c0b549d9884204f44ec803e874b01d403543a181a6028a11ec3a5074208f4208488186422202560c31f110109ce15f8272957f0f7c2fe49b7827a23f44db812892b30a344ac48e7871a239a529c36f14a50a761b1829c94470db45114047800e024c00e8046957b03cc0754abb84be0012500c13f15450f4e1a28343036a0b540b583d31401046608f8119024122e612e88b895730e2c4634ab784be0e9a476c2d311d926ee01489ba8dcb1b9420686e894d70a2c534846b08be29aa20bc171082d2ad6145813f089d2ace18f83f88e0b2acc37283910e092ace1c583890dbd0e061c081d1079d2ac616a83c6955f10041c04a69888611345344aad86c222f2555c41914d12aa64258a30954f0c84141429b85360a02552c0d3017d2a8e44e81108f4b1e941ef83dd0f792a8636683dd15290e661cc8110953f0f643cc4a9d82f2179a534c13f14d102be07e80ae933f0a440a18a1b133e266a54dc3df07b2191254cc1830249116622c8452952f0f7c39647f38fea0f6c3f94a5794ae18da52aca5510352a5635b83db0d711e963d183db0f491e863d283d70f41207640e83d507b6207a33cc67b07ae19e24b2c96502411fc63fa83d70fe12a4e16582b313fd1f9637f83550fc92a461a1831b07f12a3e0bb8596951b0f5429d4a8b8522266a544c7af06a21ea2543c9f511fd2a1614483aa9507024c03549bb85a626ea540c97f011529fe14780d3028600fa53ec143025129e653087029047091408447cb8f960d4c1ab88228cff29e41ac83510e39114634783550d75069622881a48cfb19fc1a8867c8edf1dcc1a8876e94f70a2c5234a798e460d54411463d8c7a0d4431c4a778fee0d443fe46018c0201342aa4a758e2a0d544054a7386a217a2538c6bb06a21b024eec80b06a220424a9c13f13ba254a473c9fb036a0b5447343d3839a0f4a2b6c2f105de157a2b4c56906ae15b2537c2bb0095057e0af811c94db0f5c31b4929851a24a2535c27b12da012a3e7c3fd06f11f2e3e783510f9529a608889b712a5299e0498068946307740894995868a0d0c0d888e102ba265446349299252267227fc28b09fd261613d898511fd0e66518839894b7296c21f47e98fca0d443f44a65851a262a531c28d05e22922530c3d90e11297e146827a926b0a3c49a8a4e94bb0f643744a43948601123f0c7e307ae1f8252dc423149d28d60a28a4f146a254252cc1a3051a119a410c28d11491f1e1ed87c6903b20744104a5787ae18d252ac3d7102d20761eb881c94a708144704a51828a034c1488a1b133e00fa527c28f028a266a526c24b0211292e1458a4984ce228c52343978516212c22d847b0222012c1cb8376948f0c1c13e4a4583ee04e2521c0dd14830cbc0234a3f81f601a251ec0f3015928ee1a2822303b6091c0b74a39843e08d40b64a3781e60cea456c291028a22b251ac425088528ce11a822d131d0e6e08a839b1463120c2204a2d81ce28b248fc241123d28be1a189ca923f090c48f4a2d846203ea4e5c30f112f272c1734193846610420c6c193031a0962168c2d1112d28ae10281d694530a2c13e4a2786260b9a4dbc171136d0a76011829d0509289611381d894470c6c0168284943b0a3409e88ac816702ac19580b2835705f40d5816a92df0e2c4b749d38482274a49cc0011271280e1ac8a1c937b096c4de419b8422066a0aec0271405056e0ae825702b527a614f89e892bf003c4af43c7870e0f1a0a4c3550291122e130848a94430e441574a0f86b2283a432c35910c909d612d8274920b0d5c4824a1f872205ba50ec38b030a047c092800b02d627340eb4a1b8522099a50cc9d703ad285e11681ee942b087c4f64195845e0944111819494270c2c13e4a11840e075a507c01103220482435c38710d50d7e1af88f6939f0e1c4e749e785aa279a239c38905820aba1a0c34108e60c32506c20f0415282e0e0819e941308840ec4a07843e0762502c1730221280e0d8813494030e3c1df49ff87220ab24fec1cb013527ee1c781b502dd225e44b832106d127e60f381d893ef0a440a2849106ee27d6240843e927f0a5c49f49f3844e246a4f8c227131d27be19a82ea93db06cc0d4825893d7076410781da93d30be443b49e7871a0ac24f2c20103b5278e003884093c30d8447b49df82f204424eec85f022122ae146813d1155276e153806e93b3116c4258267013e044a4ebc215041e04da4e3c2f505220ffc13389c706f12196008886493ab0a344b349d3844209624e8c0ff01d506760eb822d03b506660cc82550339273e1a889148337095c129820f024604741ac819a939b08440e1812f02bd234615f88d093970c9c18f82849393062c0c78258938f117c242498385a60ab2143c371005e0a1c4c1448f804e0dac24749c5871a0b5415642098056082409c49c380220b040c8806c8233000408c81349363060c0b5816d12ea26c24e0c183030a0b2213ac32d065209d24dfc391048e09040b749af80320d6c1c889af024a04840b6822d136526f6190831f04e926ee141828786420a1a4dcc3c507310ade15b8264936300440c188d3135626c409249b7834205aa4d8c22d136126d61c7816a9367)) (q (ReplayFast.packedGroup 6 0x2daa09cc02702712e2e1a18af49713085432d4b87842e2442097c211025d2e1623a81d692c7077446e89629707100c1fa4b7984a22de258fc9e7138a0b544fd81b512fe26d40338088950f2c7c21540d781ae075a50cc22315ba096248fc343150d04de01781371432247a36bc3dd0dad2e061ed86f496ff050c51c4b7d857e27125bdc43f0846266a5bcc1cf15912dde40883d710292d8609e84ee95570f7c1ee87d6870311145554245848a020a1bdc38106f52a1e0178a2b040a2a1a0acc13d113904be0e1812f02b12d160e081c5147d112e05f844b02592b2e5a281d893f3051408949a5851a26924b4c38f16c121f61128aca81af085443e401f803e035a256c00f095920e61ec883890f3097c43c48f3804e23ca139c01304e510d600584348827087c4fc436985ae0da2119c233082506ae1c781aa82a709644e4815312d11aa614781430d5223d2461c25b11851a9e35383d70d4514fe0ba853e96eb17c41ea85ee83a7074c1e8475587b2179232ac25503750c2632a83090eaa0c1c3b4430986120c2c3a84b738486244243ec1c910f92dc6103831916d92dbe515820506de2a1a5b6c2e706520fda5b5c22711d22c6c0b643fb840e0fea07ac0f5044203aa590cb2105cd2da6004895a96cf0d5c15e88b485a300a416848b585fe22d25b2c2591392054408e4b63844e2caa4d2c9a513392d860da816b00ce021a1b4c02906d12d7e00e809315912d76230844508ba11245adc12b16b325340894b57851623fa526ca6511362542509c1c3048e04bc0dd49978616034c1478997142512b6079806881631084425845b007e034405844a1810a2934043403784c221aa01ac3df0ded00ce0198037094100ce01a803309592d5609e813f0a3927d60a289f510e92d4e190801315812d46015820315e92d3e02588a314512d3622e846510752d1e5a3891a969704fc44e4af5950e075a4ebc32315e904e609b813913ae196a4bbc355002a264a074c0f312ed00b618b802d01d20b9a5a1cb430a452d2600b835b168f07ac5a2c99303ad08ee035823b00d92d0e1eb851e9683148459dc3d50a3d2ce61458b23964628a2444cb2304f9035e18980d701991f3e012884c84631f3c1fc418b83d628420a3cb3915f207ac59d81d903ae02cc1208993046222441a18359028e046408e81350316222259fc509167b0f5c2824b3b83d62312585c2c1161514b61eb84dc8a5714b41eb852a967307ac5154b3784b227240a98120828f082c0a3825890730f7c1ee8838966b2cd43ea83df0f892cd61eb83d90f912cce4fc825895f307dc57c4b3183c62442597c00112e30db418a889687f70db41fd488f871625c2150c22d111d0a7614e831f0541264e12081251326048a559c32915652cb6147899a90ab096c42a4b2b83b2242c0ed4b2986220b9a513c2fb144d2c9e15d899c92670b0400988cd064e09da485c20f143e263c4df89108d5324cc01f44ed89da0a2c48544ed89da1aa244ec89d02250e6e15d817907352c961488145022627d64fa837896470c0c48b826691630a3409e88b092db11ac22f827b12da09924b1c8d712f211341f48962963f000458f4a6f866a29bc17540f981f202b2590c325015929be19a89a691c70a2c4718a6e963f03cc1d248c1805a28ba057c8c1015d2c7619082e6963707644f589109633000403846fb804a10aa2c5c58b16321e340bc85ae8b171bec2c581770db91e3e3c5878d078a1e3a58cc17502e6172a543c139026e275c0ed865b845a090c12c42b982f20ae432bc3c5073102c6000811304ce077405844ff828a2a1c43a44f983e60c2c05f44f789f213fc27b46558caa196c1828656916722cc08a4b1787b21b8206ec21701b910be00b82fd110103a619580c8817b0e8406980bd085d032e0658319162203a417545a180ae013c2d040c1825a112c0604aa186760baa54acaa107be2a5258ac28d1491220644082e6923f076c0eb891f045a0962589c6e907ae1bb2149c2bd06ae0a4c1374b11840e076a033c06713f925a61ad896884db09b4173494b86ae252a587c00d15f521e61b38878961b0d441c4825f08dd28c62228a3096170e241d444c38812130a584c351128d2c1e206839a960b0bf41734895912a04aa581c38f06bd2c061ab83a8919b0af446648f786ca23da57fc13d025121de14a8876893f0dac1c38926806f00dc24f4afd86da0d3a57dc25f1081268e01689a2818f0c940634af983c6075a098c13103ad2bde14588a695eb0ca41734137826e070c09c4af3864a0cac1734af1839e026a577c02501992bb60e1804495d709041054ae9846e0762573cadf03b12b960f481d895c7089c47481d9122205b2570c18302d110d60bd8151024102f621a80bc95bf08dc07f43ff87fe0a444bc496782860a3c4b3488f841e223a51cc1a302512596000896487930e1c1e4898891e706b44794a07868a28e45034add83f607940eb4adb83ae076410888909517109422f803f04ce0344058c2ed0161216e46b814310b62a2a055c0fd01552b663fa8ad787b2201a4cfc2f5133d218609e886095ab07dc0a64ad3872206be11181ae818f00ac06342a7854e0cea568c39102d525f60f181fb03ad069e1ac83a2819725f418c82070656032a08cc1a7023128360ed8a0d03b12b3e1658922959b07e410b80c69597) (ReplayFast.packedGroup 6 0x15aa374cb170dd1217642e812a90af0a3c42b8a7c920f090c0dd48b9910e2cc2456c8ad120d0ee61c48b0087530ea41dc838485cb22e416982e5055508ee009823a8cab090c32a822887730d441dc4271802e09c2190c01300e109c658282fd064209c247dc357047923e62ab827091df08d40f78257033d08f61c4823c8eab260c16988b906921d5245cc8b9130523ae01288ee8083073c0328041013523560438089004a042643f81088be70f142f948b9869223b2456c00111f1219e4c8816b133209440cf45b18b62177c0b987108b6305dc2d8858e8f970afc0098321063e09c23e3c011157517de2fb8b2a8eab00a455345f790f6087c111898d136517ce53e8399929e0dda1b1c4a1013624741288912853304fc1cc4293863e0a4a142c36305320a122f7c3d907be1eea2f2c3d90d9516c60bc81750b61172e29e83d70a71122653e848906ed17163e387c88b4707cc42d437782860dda2cfc13d02251676123824104a2093456181688ad7266c069828911f602fa2b3c9e705aa235419c455b971a0ce22abc327163906a60d481b31222196c0b6409784b227b404b40c5818a020a04bc01d012e2b2226ac01d1591134e1eb85e289a30f6c2fd44c980a6160a25bc5b907b616ea1f6c59707b616621f5c14707aa1d520a3c5cb0bf502c600a814681472a441a38343068a249c05180b107ae16621f4c30315ed0f0e226846b08be2ce2058c0a3068e0d141a185ef124e1652051c0b107d2173c05189dd123e169c2b38abf0bc628bc18a802305ce136c1768a1a8147028c54480a315220d5c05885cf123e16741a18867145e2cbc18a802305ce13441e1859f02b10f0e0ee81df03b2155c05980e71241028e05883e90b9e134c48f827907b2028c1f5856b145e0c5401182e709920bb42e240a381620fa454885cf07b20d5c1e1813f09aa0fb40118a2f0146254445c855a8147008c51783c30ace04fc0878343087e110c2248431128207c40ed81d7045a077445c855b060207bc17a898b0146223410a8289016e0a0c0248077096d13562b385e507c6286a1f6c3d909aa0c541f6459f83e22aca1f6c9d707d90f0e48f83c30b45159e22e84610892111409f8b5912810fae1f58567040e167a2f8c97906f207c42438a3103ad17961488963164917761ea85d68b9f173c5c785fa8b9f0f542e5c3db0bf917161488963115915a60ec81db141a083c12681ee8a8b0be417344d3840e268a1f4c54507d20f642ee43e981620f0e0148a2e81630f0c2f983c307d217dc26980b10f962e5c2b483070b9608142f883570b89172e5c581d70042077426885c993f215b647588f48163134c2fb83c307d20a2c2e485e30bf62e5c102856f1716292c53d80210ada118c26d8145016117262fb83c307d20f642f282051716075c01081dd09aa22b41f18b2489a717dc1e183e90b96173c2e48357040a17342de8b8b03ae0bbc01081dd115a134a2fbc3c307aa0f742f143c387d20d141a185f714ee2e542a285ef0b9a17ec1458b970ade0c2c4448b4f114e110c24282b305da0b9c5798321078604ec0a284db1256012403c82ad132a175c02b85b68787044c088837703ba05c41e181d903260e125cac5f717270f545c7c3d70bfd2226235845f111129de2fb89dd14ee0d5c5c9488f87ca0de22fbc3e909b3009c5b743e989b20fa4240455d843e223c12c43ed86860fca1f4c5f707da2504226846b08be0fa459c83e90bee0fb44a08447109604fc08789dd12a22e3c2ae4b9387aa17125c7c357156b0f5c2e3455d86ea0d742ae82fd05ce0f5418885f087d317dc1f683e913ba2a261ec87cb8b820d5c2ef43e99282111c23d884b089a117c09f828b156a044c133837907d20b8c2f143ed87da17de2fb87ca9453125409e87e9973a11b23e5ca890a8917de2a283510edd17ce3f485dc87db0fb426cc5a707ae16aa1f6c4d903e2075c09f81dd022610fc1f684818b9a0fe61eb85d087db112409481a1090211941a28343051628a413d837906ee0c0c16583fd07da0f0c1d883f9077e17da26cc9dd07ae17cc1ab85c6873b0b541ce44d189b20d5c2684231860608c2004c0090f95167e2d485671346167a549c1f115452a462f78a8987ae17ca543c3d90bdd29de1ea85f09347268c1988a9094e704fc5ce8b5d14e311b459c49dd8bde0d5c2e141af835e26424dbc1e914111fa61ec85448f970d1c420476f87ae17b21cec345068606d40b5839d077d19f61eb85448bbb17741a885de8a8b19f4544854514ee01545cc467d8a8a015c53b463d888611344db45458c7a2a2433e846108da1f2c1a3834313ba29c40268a731376278c3f4876f0a89277631e8b8e8edf0a341328a9314bd18f633e84610f960d1c1a28343009e014c5398a7114de26ec4f189dd0fd21514146826504ce0acc17882ad150e18f233fc007157519f633f8345088a106433e876f1726151447e813d136e04a40b28a8897270d1c4f18a73009e01345cc8a888cfb0d1c4ca8a890cfa15144f1804f14e519f61a189bb0fd2009c5ca867d132a2a2455b87cb172629cc007863d14c6014c4ee8a6f14e12e7620c844516b52e6e4a6812a8a8b15041a8854497332e345384a7394e617ba5cbc02b172b080c5c54b938832111433f8345009e2a244ca89b70edd2e461ef882e971f2a245c6c3451476))) (q (q (ReplayFast.packedGroup 6 0x2f0e196880897831f041eb87be977f0c3c2a24bbd80a61a4a5dbcbb70f392eee1eb88048e131c341eb870897730f5c2984bb787ae1e62196c3db07aa201a058c3db0f8102ae196837c805f02ac01780b0976b2ebc120820b04a608a25d7c1d7033a093e0f7824f04512bae0eb8aeb03b123065d58650911b0d6c21740ab925607ac48d8015068a23040eb82410416094c43d888d023a2ebc00a81eb16d602aa5d9c7d50fad2ec61ed83d50f752ebe11480e9033502ae0c180aa975b0f545cd498d944a263444c4bab87b6194a4fec9fd17531cbc1eb87328faf1f5c3e9c3d70fa52e9e3c383d70f112e965d187bb07aa1ef25d1c3db07ae1ee2418c82f07aa20c2416c3db10590a16187828497430f6c3c44b9f87b618322a4c3db0a9127460e481348c8f0f5c32341198232104c12c4687844e27cc20989d08d072e7434383d70d051f561ea83db0fa92e761ea83db0d092e6e1ed8644905b0f5c4164b99871e2daa41ec33b10792e5e1eb8744971f089c5128b8f141a079c07f887c972b2d3c3bf83d70ef52d3e1ed8b4e971f089c44c859d14192de600884968b63058c2d848fb857a23ea5a2c1c316f11ad612a8b448be30e2c2f845e58bca1ad245cc8b903b104de1b88136874b00041d2456d80aa15b24d1c36113450c66065831887730af41dc4b8983862e22021c38f00852e065c086f696d722645b5824711d12d663d683db0f552d3e1ea877c969307c444c4b2f87b61baa3a6c74f07b61d324fec3db129f0f5439848db80a2161a16bc14311b5010e12e884705ae0da40da8029010e05ac021806313f923fe51c894f11fd00e606980389647117c59146b98d721e4a2f5cb2f0bd52d1e2268489890a122259cc5b313c61472597c3d50bd116fe02785be8fb71f6c299893b0bb12c9655e807380e612b258fc2ed03ba287258bc87d031a2a36480825884130aec1044985809e174a4aac46b08be2c5c24a461f827a26121e5c3cb033d1566546853889c3187c2ac895509c12c5e1818917124d17762ee85d8960b05f412c426f86ae09ba57bc353053e09ca559c01d12d115ee027857a90bf04f447e885f147125a658f802505aa25a44e24a77851a25b2525c053143301342c349d9809e1b8211dc2bf12ae213403a823a936b04f4146896d130b110c2268b9b0b3d25e609f89de92df0a344b6863c9147125445189269223178c0bc881091a30c0c1768af68caf04fc32b48b784be278a457c00f1575223e02685cc90c70d0c46883270879195e0bc86568fd305cc55146b987aa1e42227c13f051e17244a6844e8d6f06d44da467d8bca0f8435a464d83561ae41b683db0d6d0f860d589dd06de0f8448989dd063206ac1b3836d0cfa0d2c1a186af14621fa42178a4b0c960b3458e89350c991fa6353867d122627740d583670d5e218c3f48a4a90c70db451846bd8d7a1afa33ec67d162d1af61ed86bc82df24440b7467d83560d844ee45f18aba25e40ec4579851a297c4ec84628aef01442bc456d80a2015c2bb44c187ae1b3225fc56d0921103615988ae8297009c0d6814a841305e445041ab93ba13640d5402b80560e2c0d88209133225ba1fdc30311e90f8e0a28443090a223c4fc41ab83560f8634c83d70d2d06ae2f281aa879b2b340f74315858622da135c33b10c506ae48983150d6a19f412d88510d5e19f44ee831907f6056c58b8a771296103c1e68a4b160a096c436813f1462192c14785f103560f841f184bb04d612fa0d5c38f0d5e0144534857f13f610940d58a07143229fc30243cd956604fc1d683c5130a13cc278840d079a13024c2c13f14620a3c4c24b178d7e0f5c35d498d83e226324c2c2cd13090c564ee867d0d6a0c542a24a89802625221fdc5e513ba19f448986b50d5e096c1a9842f06320fec0f88a8914ee2c743258b170c9b19341eb885109e5193612d864c962f04f4069815902562a8c0ee81df089a111c0b881d90d821094425821f13be00e42bf808d002628fa584cb1709e5193658486ae8c9719341eb864a963b181c1eb86049513252c53b43fb86a610bc0eb819d07f519f633e85e587be179233ec6a70d6a19f44ee8913151209843578ab3056a28c45928b1d07ae2c26278805116112c761308b1d09e52c9609e8b5d13392c760288b1793c6160a584c9e30afd2c162798b0187ae13c2561c13d15830a344cd4ab38d860f5c3604a7b851a276233eca7b156619f435a47e9827e1fa233ec9dd04c2251c5448913072a19f2559c9a30d692a9610383f48cfb28c4539867d0d7d0de609f837895130c545504a7b8d5e29de02b8a2e94971b1c1eb86c494631ab41eb86aa8d6b1ae41eb86b4945f1a841eb869c9437003c4a4431986322a823f4c28b059a1fa413d48df859a237a444c28d1112167a4a5c25b06ae251a49fc25b12950a5e006893f052e2b024eec6a51329268e1308b08932b1b341eb86c8822b05c408a46a587aa0f6c36546a38d461a92444c88908851a8e1ea86a2931b07740ac49639692246a1fdc36112c60fd218dc31b07f525e60d4816e8abb2854111855c92c7100c0f7492b802a2d1a21dc43b1549249e146826692430bb445346b181a61aa2357c6af07ae1ac248fc13d02550f4e14885f2873b0e741e9469187b61a42347c3d70d1d244e34783d70d2515ae1138b10887304ac22684250872) (ReplayFast.packedGroup 6 0x2d1a0adc0b707322c3c589815b075e1424147814305aa2df449181990b321c9c2ab817709710ebe58983d707b614141478143138a2df415e819905f2155c59484b9151e1c921cccb0f12d10dc653780b680df01bc189c3d907be1cc2187c3df0a1101be037870884db0e6446b406f80de0594537826c85370b2c1554281809e1622136c6f90e061c4c387826d0dde0a2c14d84fd02862d8c3708b7f11fe113414087108537097c00e84570b1e2d8c4ec426d961e13f41368b630dc109b60a1828f034623fc42b8acf0e2101be384806f01c108ce15f801305f223e2070c70107ae1bfa037c06f016f1c641eb87148163218c45e406f82ca02dc037884d01621a2c02685908163097c05b800500de2c3c0ad88c3109a02c4066c0970d2502c605883b281930f6c2cb40b1922602c4147804d099902c602980b5009a180426680b10b0e1ac4070830304d901de1b9834e80df02dc12f806f0d1a1cb403b867f009a164a03bc71b0de20a2c0ad82a30a06050c03b864f16e20a6a03bc503009a164c215860915e6129a037c0bb016e01dc34980c900ee033437b828b016e056c151806f0a121c9c0a185f3078a0dc2066c0770d2602dc18780c98cfe025e026859880ef02dc1d7809700de19fc03b8b71003e07e42f8869100a62cba03bc3b10c9101be2ab825f000a056c119806f144e006a037c9a904be10ac49682c106262bcc46780cd019207e403b818d00de03ec5168ae8812f0ebc1ca80b7061e1a3c33f80b51496025c02680a2875f02dc20a83af0cfe0ece1d9868e882b0d7405b80b5061e19fc04b8a4b0d1d025e59588bd043e088c1b98097081307ec1ffcb6d063e2ca21d9c3b116e20c5e1ed8316876301342b243af82b60a8c1198b71075e0a3c27b43af875e14043928143082a12f21d7c3db078a141c37a81430be60dc625e83b3130d08ce11984e6862f01342cb430f82b60a8c05a8233167d02de05b801d02b602ec00e8b3f1226050c14780250002014c2ab80e10dda233420784bb0dca0386595821f104612d407084b301fa03ec138c2bf04e10b9639683d70e510a6e1ed872a816f00740ad80b701771c841eb871c816f007415180250536140c378864f0d1a0a3c0a180530dce0e44595896d1046113425a88d7016e02ec354429b803a0a8c59f802504650a161eb86f285030e244b6423382860a3c4898053046612f45c08143051e0a0414283b30e0a04a44b6844c8503050c42b83af130d08ce489805302860a3c14086db1656087c41184b5097a038425980fb15ba17c437b8409046612ea140c28f05020a14382896d089a121453e83b106ed0a160a183d3076612f2140c8a505da2ca20f9c4a301c212920b2c6d907ae1b5209bc05100ae133a017c64d005b00a4017831705ce00b41698327050100b6017802d107a00ba016c103005900be0148971005d046626e83d709b502c62c88143099900be5df8029050a00ba032c3d70aa100be25480650052097445f829b00ca00bc014825d117e0462032c02f026e0194058812702ca0b9418780570ad214cc3fc8671100a07cc316432d8c8e190a187c71f0ca2182c283899f0e5d059650d816505370a6c1648754850f0f5c3974165943600bc08c40b1805e02c4143856914360592058c02f139602c2172c7ab0c36148433187b90dd607ce17a8a5080cb09744e58065119615a2032c02f006209e4032879b009e1f6a032c02f127601920b2c743009e16a209bc02f0fad04662ec8bc481631d0c02b875c80cb015c5e1402f805e01941968119005e0974014816510a622fc0938b8f00aa01441ed8582805f21640588bd5065a2e740b2802904ba22fc09b8853023200bc08781f300ae01441728b7910b616ca172c4df0c320ffc30b411982ca02c41b88b94816300a412e8165117e0c3c172402f805e0594014825d117e02c42b6830f05d60cd408c40b180ca02c2172c2e715420b9414d82c88adb2e8402986a2823316fc3c1402f805209740b288bf005e0464093856d171e015c02885ac8adb0594014825d117e01542bb413782ca00a40058496823304643a68287016104660b2856d0e9a04dc57c81fd023115b60b2856d0e9a0dc6014837115f22bd447989d303fa2cca2b6c1650052097445f856c82cb0594254c065061e12a21f0c05507c112a601482eb112e0d245b5833a889701442cc40658052125c169839113fe0a6c5958b6b104612840458065130624721f7c34916d5059642c8bb1176a2f4c09385690faa168c0b283ef175607cc5cf83db10b61c821f7c05709f505965d88bd3024e2ed42b485a315e6056c59d813d07b62f445e480d302ca0fbc2544165827a07cc0698aa302ca112a5e8c0570c5d2cee5d88bd3024e2ed42b485a300ae2f422d1cbb117a62ed43ea8b3b07b618743d685a30cc915a62b48bd5861e27ba5dac30f05f60b9a2b4cbb50ad12f4e4e58b9497a30f6c29a428785a60a1a5e7c799179b01442db4bb192762ec41ed83d51797013c2fe4bc980ae19ca5e3c0570bb52a661ed87b285370e2414d49cb86e2272a4c1c92f07220b244c1448b80222a6214dc02905a6122c14d4af195e2020a42cc02905090d8e02b80530d5d0a6e4968363061e0a6a0a8c15110b12de62678b7909e9272e01489ca8bb3015c02785d8978b1e6c5e1c0510b712eee5e183db1775)) (q (ReplayFast.packedGroup 6 0x5c1ef83d90fda20a42a784bf060e133c342435f8a120c4c2998b77161e05d42e5835f1206013c0d18af70bc114ce26f8b0f02ea0f7c1ec835f0a9e217c41a414d87be0532284c50709fd141627a85048a0f140c282c0570fe1140e1ef83d900ae201a280c33708f113fe2f787a089f3202c1eb880c89ef2a4c0ed44f587b20f7c5e544e7802e252226fc3d9172108c60f8836702860a3c11888f489a721044b4435f871a0d7a1bdc01d06f503861b080e0833300b40cc40af84a602ba196cbad06590f4603183d086e300741b844cf84be2112266c00f147911f614286d2821b043423e44bd87b220a225cc02d04c212e2149c2d105260af447d88ad073112ee17c8b288973273c03744b5977214d2259c3ef129512b63ca83d70f2112a604c84ac894f134c2f3413387be04ca252c81307b62052251c04f0bfd12361ec83dd0a9911d602885e688d32aac2e2446788c229c222bc345085d112e29c828d0f8910ee2a1828d0f9910de0158608882b0a34201c33501390fb602b88da87a300ac37e43c5812a28fa1dac017074d06c60158706835f015c4c241ad80561c4a0aec02b0e5905361ec87ec82670f642a7404180822ada098c0270856003c079834b10fa2bd44db81f704b206b44e8890081af06c401380bd026205741a48365118e05ac4cc82231592072c12c81f7029a035c099415d826202f40d8802711c2057452281fd168a096410f81d9046a05a2098c1b104062b1c4708131069208540d743af87be20221bdc093000e290a1b8c093000e0112187c83910390b9602785e2850b0a14172430b90320f6c40d42e5804e2dbc40e414b86ca052a143c3db0a790a160138b6f107102ae055837e840b0f741ef883680830dac16a81b70082271209ac28f09fd0386200829f06f501060138087008204d2015c313005a0eb401580e08043008433f419987220ce44b5406385ca00ae03182a500560c4c01a819907c200d4189826116d60e2c1028051050a278c1eb8594850b0b3459e892907ae0ad4391420580560a120ccc2cd054a1bdc1f0826116d60e2c10289e3089502a61308845044e289408189eb01d602a456f823713da24e2031c27900c601bc18989fd02130d84066cb2901930c7c19483f280c700d452980630e1502f60d88b6b11322894562834903fa11d40ae402b862600d4497802b054a0b340288055019219f45c682271132289421781f1050e15540ee8565099a2b7c0758101017a24644c0402b805609e403780cd0e120d4c01a8aad17510336437831314de08cc06640c9862600d406481990cf903265378912805700d4189892f04c2294c03183a71262005c015830b03e21c2c16688c102120144064430b804e06c444c813310f62d1444142058e4e0814284429b84c22112143c01305030be444041098e66142430688d9061610ea04bc38b057a025c17c829f04dd018e1c88ad30212009c55b81b115a223a44cc8ac90396018c04d8ad504b1081615a892882132b4c0d8820315a22e14563402b805604220ccc22704b621143e78103002e2b9c075402b957206c4015855d158e08540984109840606c44708ac7069204c410a8866819f23a450589f0806b00d458940bf86ca2d4201ac0570e1200d405dca6f033102de134827f05660a6a056c28d013b0bac04e82e88153076405480ea813b0c0c490406184060c5a01ac0b7006a297402b804f14c20f7c57d80070b3100d601a8a970e2500d63748057050e29e41028061016e09e401a80cf00de0c3c0678109060e0f641468b15148e0bb4234804f086e02ec04e800f01e602b406883310daa13e405f872f03e22322084c3df0ca5033e55b802716de0c3c02783ed001e02761ef865314c61832030c25f040a09e4063806f013a1bec03083710596042406781f1050213f452c86d285030a0413f8a5f075d0a06236841906de1b5a067c0250206243406741098da21bdc0d18108813b097c42280c7040a006c04e8281076a0b2c0278585034613342c7828d14be118c22d846712c207c424643b5804a040c04588eb038a06ec1d9c225110d0186012825f108a040c04588eb00c2025448380ea821304241da86f4875f0c1428341098dde0c1437a40018002042404542059626015c1d7820504f20ecc037804f0b1a0ee600989e887671364102870a8763015433e43af80ae0eba063c2030206031c06743af840a1c0c1028a6086270c4c05b436f834604b2102c20506dd0a1e5de83df050d0dbe13c82a500de0dbc3748af7075e013c2cc43af87be013c2c7437186c22a945088b110806285a1b7ca6f04662c4c029804f0ae503361ed80cc840b081400b8ab6850f014c3444205850e08141b783db07ba1c621b7c3710e6508161b7820514560fd40ce821903dd0e661e881cd04aa10441dc437187be1c5a143c233050e29bc17e801701f32bcc07c428794de0a1c1b8894f0e650a1e1b883db050d0dc61028317975e076a0bbc22711c9059617488d105d502be57982fb03ca02ba04bc97311f501be070806f0e120c4c04b40bb87be166204bc0bb012e05920adc2fb1651025e1b8815b1226025c0298176812f244c12f831713c6025a18bc91304be278c1ce886d062d05de12f89e31431056e0ad8371033225a40bb419980a6244a0bbc38d0dda1b6c27a82d507b60a2c375896d06ce) (ReplayFast.packedGroup 6 0x6ce3578aa1060609f4231845b13160adc2a940fb8236057c1aa80fb038e1abc55681b2838f03ec033811b032301442bf40fb82be0d54033811b01f61abc5568190828f1a9c08dc11b028e013415341a7838e196a0a3c067009a0f1208dc2611152051c0d3815f055a0fa4026806709b617a4138846704d6068421381f100aa29fc0eb85d70ade0a6c08d8ad0855b013415643e9809a019c004855e828f019c1aa81a702be0fa4556804d028d0fa60d38055009a019c2eb41a7834e098445441a78012019c244804d092e0bd4033815f0906015413083e90722104c208852d10420b2c4ff89c105922b440d38945076f0edc4b943e995420fa42ea4489809a122224bc067009a2ad2241c15f00aa120a244c3d70ac1120e033804d06aa0f5c2ed8aad07aa17fa200c3d70f810ffe1eb86a087f301340b443c987ae16ea07dc05101f50f1601683f8855b019c2e142a780ce00b42e6420187ae13ca0d9c6a50d91064635284c082bf019c0af8169009a28ba0b4c5bb07ae16da0afc0670243014c027857f01f70f5c2c1406d871a2452033c01100ce0394241806c81cb00445c68227082626ac44c8ae102d2091c12c406d80ce0804004806d174a21940f38a0f10f60644016807506b20044130850510d626a4280825914260254072890080db08045d2801100ce125c4be8505139226a40368335058901c60e78259044606cc57040678912004419d8067023a060c5688a3303c627b2033c26113c6004414d802d04020cec4d48557174e12b410081270012057c033868316822e8c3d689670f79019e0938011040200240af83551596079c07d8067147e0484038808d02760acc1538b4113aa1a0a153c9a50a41019e00883551596079c27b811700ce22e40dc865484030f2453784e7024e00240b1815f00a62772033c35500ea004455d81210402019c15388d4840327141d2890f055a0d241bf415f802225f4200820102be07640f383c482bf08a40f3815e840308041ff440180220d541b08acb03ce13dc100840107e9141610080e689ef00441aa8acb03c62cda1e4c261002222fc1e4833b09ee0ff44be89c910e601b658c806d01ee025412c450183b606745168a8c89ef140419dcaa10676269a1e4c489002200b456581e703c60d8c28289c904b2048404a8901038613dc1e489a901cb039416c80888a0b0d8c280c22503b608041fe43c5802227241e2825889ef0b1403644e784c2278a244c01109070d6c140443b8a9e0f6c2a6406587aa01921fec0571775054612c89c902a10b5e01681ed0fda08f61ed87ea83db0f541eb87ee833718a41eb8626831f19b41eb866a82cb015c07ec7dd07ae1f62073c22503b50056422867a801300245b4891b03d6005407389f3023a087c07e40e7923607ac0eb824112560d5409380e7031e0ff2073c009005a005c0b280e70f02013c2de40e782ca0024495891b03d6075c1208127002a0d540cd815f045207c400b80b301ce0bac1818ba703da0f5c29482d70f9907b602785c282cb0024495891b03d6075c1208127002a0d540cd815f045207c401680170166039c0b281ed047a14aa0f6c1ed07ae1f9a0b2c2e905da0bac1818165114e0a3421d83d70a81057e12a822f02bd11061468a7705aa122207cc05701f1062e3ef85e10a6e2c9c407416982f604840e18168823b122c0c18a07068a0d5408e897502d6075c1088b651399002600a801703d6075c0ec81f1132625dc1878b35068e0d640c5800912921102004c01503d6075c0ec899303e2005c59a897709f208f400485ca888300541ef83d909be12f43f68685047a0c1c2a788e313c617f21fec3ed045107b608787e51255063e00a825504a607b40c7815e87db07ac00a80f301650f0e00a81ed110903f607e80b2847b235c11e844c84e30f0c53e40758f8e24b403a89c284d70f0c46b423d82860a4454541078372041c041413780aa244a07cc04f0bad005e11e888d047a0bf400b82e901f204dc51b8b20826f08f421783fd01f20d4c17e82e9002e09c41358b2101ce076c0ec81f103ba00b4093813707da01ba09bc159026e2d2c297427196d208f207cc23d05fa005c537827101f10ff611e82fd002e0ba42178b8d16420cec5958233043e03f218ac7f707ae1fea11ec96307fa08f45b383910626005c12d830f16d62cac56e89e10bca285426984e709ee2b4415981710a0213e418a8a550882120c02689b90bbd14061ef83d909be12f42fe86571069139e1c882bf055e156c27344f786722882273c2bf1169033e1c880ce87fb0ff425fc4cf0fe10ff625f83fd062608f400b825b09ce21042e5813d0a0a0f5c1af823d044e12cc280891109ed14162e5813d06be08f411384b30a0213dc54e881489cf096c1ef83d90d0a20d427388410a9d139e1ec83df027a25243f682cd060e015442e8b490bc9133e1ef8ad6897b0f7c25e44bf84b6005c42243fd87fa1fc41ef8ad707fb08f41c78b6b06bf01542f24315862a13e41eb813f1022277c2f14315901a20544bc85e6847b13fc1fe835f06ae0c5415e823d097e0e6218ac50506be0bfc18a44bf84b60d5c435830e87fb0d7c2848b0d061d0d7e4b184ff0626139c284835f07fa2ddc18984e70a120d7c26f83fd961e05d426787e1061e13e42e584bf051e27d41818a0107fa07c41fb44cf82ea)))) (q (q (q (ReplayFast.packedGroup 6 0x15fa08cc119027a028c0ab846b08be125449382e3027a028c0ab846b092a0c0c22f892705da0b9c0a18372814704f412f83ad071a271453b82b3088622ac502817501462a420a1c13d0286055c2358495060627bc0af4157888611345028a3902ad050e4e28a6f0566129c0b988aa8233013c08c40bb81f2002405d831281f301b40c08057028603e4007836301e612fc5b481a70969050e02b818100da03e40d984bf04c2050c4f181f1096a04f453d8447025506ce31783d70c55050e25f826103ae077407c89e3111212d206cc14303ca036407440a3872a173c051886b02ad069e5908b1f0165061654385de830704f41468b5d04ce0bb4173830312b212540f884631552075a099c1330b95060600480570e1105ee31f83df0c61050e4db80f310fa09640c684a880db01b459a806d061e005c03680090286048415f884d10c609cc1a2823b0f96255c15783a507e603dc51684051249048627a815e8207284458881030241057e02784a682a7096c1ab88fb161a21ac1cc414380da141a090c22d049d040e5088b11004a040a08fc0090625040e081822d079901b608f8bb30242047c130806d00122c3c0b1801714de0c5c0f8823300ca173c09e87e880db0a94004812700de0f441a9806c8243047c1fe406580ca10ea08fc11f0242014c3538141866a0c44175412194de08cc090411f8286054c08f814101f20b0c13b83271209055e2fc83d70be9050600b8163072627844ad831900ae00241e8831502ae05040ba83d71001055e00483d1062a05044a983d70346200a0a9c01301f1047e1b3811f127e050a08fc11f0287015c5e0411f81f21f3c13089e3023e005c02b83b9062a05041eb862f0ce614d451a87dc82831ff431587d90a6219bc52d8874823f03e4004812700ae0ee403740ff8842118c52f40fb9566239a072c25f09a500ce34f804d0b71005602686c88017089c209889913d603ec1054009802a00240c2838b06b20504568898f082600cc08f800b136500ce1ac81e3034e2622005c1571405002600a8033001203940058b8d00e203fc1aa8347068a0d0c1ce88a91376050a07fc01500162e34156400b802a054c14084350016005401980fe82a700540a0839104be002403880e500660c3c0dc8b6b117621e40a1c5e50286013409441438b9629543f084f914ee050c026848516ae177a0a0c2ad002a00cc1138413061e2dac4f580fb82be06ca072c03301f603940198015050210d400580ff9596079c12c822304d5039601980e501f70d6c59a40e581ca006410040e581fe00cc59a80e5002a26f401980fb137e09d40e340fb802a26bc0bd89bd082600cc5988259039e048a072c015135e05ec4de84130066287c111825903c6048c4c9821d038d01c60088183082601c41a28b8d147605ac08e86b501f501c62098183002226ac46980e500e228fa07fc201002a0024093835b01fe122c4d584130282054c11189ed15c103fe0048033030211fc00a833703ce03fc0778166830300540c0803300120cdc07f80ef055b00cc0b341cf843a08440e3c3f7061d06e657e830e81df089c077416786be12fa0afc17b02ce279412c414183ce00641ad88d3030624240e780e5147d005601984ff002a0adc0a040158282057c12f89e302be00540a082ad078a0044019825f166a0f641ef82f10a9e1fb414688a7060e2114342414189ea0052086c053009e154a073c2c9138900ee1c682d503720f0200ac2e5056e0fa4019815f05ca00ec40f801104be1f8c00a8afb0a79005600480330c6e0bd41468a6508ba11842118433002a29fc1d0899b101a077409d888a8077004412f884700222bec01983d7063e00cc3f082630896172c03a8811098e002452b8011021e016412f8abb082229540d183d309f229d40e38acb03ba211433c803b089a0dbc4b281f101ce272201dc0d308d61094218845f14be266c01d83a1133a0b6c167814105e60432208c30f071a21e41b38a7714ea113422043e985ca057c0198b35078b0d6c139c43d064e09ca172c03305ca013c2f3437380a615ea18fc0530bc90b9601983d705c90ade0088948855b002454d42a780a217f2140c1e3135909c6112826b93ca0c3a100c0331669071e1aa81e302ae048a0afc15f0066141a0e2ca9f0f2d057e01984fe82530f6455f406780ce18d41ef864480cf0f64536403380ce00cc094815f044e1a1c4f5887f04b205ec0d9c9ed1589051e5e68051079103e60a380f882bf00cc53780670366057c5e741b382be019c07c415f806629bc033815f02d206460288bb682bf019c0a3c3d7009e2f1a094c1e7141100ce019835b00320a0208dc04d0bf900ce019802d023628c2019c261115200ca07dc1e304b100ce08d815f005a043c0a380fb09da06441c88033025206cc1ac845112da13c436286c1028612145ab41b38252057c595822308260e442fb802d024e22f41b9897d04b205ec56881a9023d04a64b4815e8067057c0c88391005a051c08d80fb09da25b424281b300660d6410083d70d8e1b0c35f814316ad00ce0af819103660e440048147005a046c07d84ed12da11345958223082617dc1518127117a0dcc4be825915e605ec568811f034207140ea812916da080418f827100660bd430141b382be25a40c8c02d028e046c07d84ed00ce00240d981910d5d) (ReplayFast.packedGroup 6 0x316130828504be1d6412b825504a20dc406289ed01ed03160498003018a2d7a0f1c1cf03ae078c109821106e1078e1208007112209641178a66839f024c001822d02f6196c122825882f7085c10a837081c7097c1a580450356038c0bd41c7846e299a0bdc261050a097c02a875882e7000c0bd40e384be0d2c02281ab00aa097c02281d903b6098414280e3162205ca071c20f0006024c071817b848e092404140e384be0984142834d16be06a41b1873881b705ec39d406983f60962022c045069a000c12e825f0696001c0498849010601a406d80e3120207341de82d881b701a412b8255000601140498083020a076444980da81ef015c39d40db84ae096c12f8007150624040c682c480d3000c022809301060414003806903b227ac12c80f7046a299a034c003008a024c0418849069a2dac12e825f0696001c11080e31506299c0cb82d9073e0ef2022c34d16d60984142825f0696001c1d9804504ae094c0dd833700d2065c06d8a8301da0e7c04083ba81b7095c06d89ea80d3095c04989eb000e01a406dc0db06e22e2456d40458766001c0228259044203dc58d8a66808b000c00381c30132290402241b384c201b43d241af83062b620d3c29f0731048e10b821b0245066610f8ae481f709844e740498bee155c5798048810f0af417c826e803f2d8c0cc401d92d62d8c19c4001803a03ec0b281b505aa0004043897b034e07e400f41a7834615740c389ed143d068e5688a15131d0656130846e80bf017c048418b827e04f42a140b7852a062c1498905016e0a9c40340b7852a00b405b8a23061d062e0ca829506a60da407040b787b200b414e8263052a02dc0c5881f0a7a19ec0ef813d01a6254421f8443084610c401c83a101420bb402d88770026179a0cac02d061d02de1b480b6831718dc00b87c8831314a400b84e483030f643ad417b87be1d120b9c3dd0eb905960da89fb12d20b544f38567003a2a020b1c339055d057e1a582471341057612b81c306f5055e49e82c108e624b403c8188829b0f743bf40e7809a179201dc0e7007601b40ab84ad029a2edc27f838d02b62e9c4da815d04be278c28f415d84be0f5c30e81df1112278c291415781ce01b45db83f909fe29bc517414d897613fa0a0c06d176d039e08c80e6826f0144240411980120d9c1528b99022b01540d540e7826e045401d806d01ce04640a041438f660f5c3d74141828212b45d3814d07ae148c0a187b2829b147c3d781438c3e0a3422f88f082830d4401b84fe826f039c0368115077213fa08ac06d0bde01b401d80e7022a046627384fe822b045427f84ad023204dc0c18784826f29cc5d341198a3a29cc28a4115895a004c00b825b022a1e7c28d8615108a197c52784250842113424284630462250208acb430a8a0c0c22780f98f5a0f5c3d440e780da051a01dc06d0012049c01d80e700de2c4c1c786b7036a27ec11780f9022a298207cc00906ce046416a8a6081cf00ec036800901ce03e208cc3c707960efa07cc00914b9039e5cc813680770024036812701f201bc01d80e70dc21c0c08ac8b712d1039e00482611626278c073403b81f200ec01880091626039e4b48708807700241b380e70dc213f43818b99036a00742b38ab112f600ec56440e78012049c25c8b1317321adc0da8b0313f60654117819f01ce072c27d831909a903e600480f900120a9408a8009162504565cc83e081f31b845cc80550d1101b607c811500da04640a0825d005210ac1ef83d90a060b441698943028604f40a68a39088e212c47e8175105d05361ef82050c8220ac1b682f102ea2a14141414385a609744f18029028612320a0c06d023203e40a0825d13c6250c16982d100520974215802d029a04f40ab81a31472218422381dd1096075c08881f102ea12940bd836d063610e433a4157827a00b41858633101e0db418d8175050619dc47e828916f505361698029005a15640a1c36d154e23b20a0c06d005a141a08cc06d09ea050208ac06d022a2a2408c411589ea01b408a893b005a2cd40168b0f035d045603680f9022a00b412e802902861f0c29281a3027a2184234804f03ba0db418d85c10cce10ac31088dd0871050e0368029109a0506016815e823300b459a4115805a04545448b34822b00b416881ae81f301b4004802d062502de004815c80db01b405b80bb829a1f8205bc06d02ca014c5378a30814703cc00789b710fa028c0f2887103ad028e00780b304b2077408a890080db02ec07c806d016e028c08c831e814726dc08c825f061e2b7405180f310fa096400788cb12020254099817100d60acc45540a38232002412f88cb026604f4051815708d6117c53b8495124e0e2417185b110be062a08cc11900b2097c465814102c6187c0a1416392aa050e02981428283097c4658141066a02b40324119809e056c2e740b780da03e405d8119016e019c12f89e3026604f453d8a4d088e04ac51c81f103ae07744588a1d05660bc44e28816816f014c05b844d00b2002412f816313c629bc18b814303e2247a05bc25f016e00240b1831703e2117c212805913c6014c58e8143027a0a34493803f013e05620a1cb011611046603680bb023203e205bc45f08d60cd417582e906060bb405b41218bf20f7c2f0411982420464018825f14de013c0298b0907ae)) (q (ReplayFast.packedGroup 6 0x394001800080d32cac111806903ad03161c8816d02d6064c1db83a281870d0c06640bd87ae01c204cc09900e1029606c802d0eae0294022800b017a1d3a038c00b0e9e03640168757014a011406280bd0b55002e49780a5008a0354061865d01b20294022802d0eae144c06d874f00222e5428280e30c2203cc3a2807116d6002c3b88a350db103ce052808281c703640528045005a1d5c28980db0e9e115c5b580e28187036405283191729029604280c30b55021605280d901e61d3c0018513082a1a64001851301e61d3c14680530e8a02144d48b2b0c2228b42ab8af301ea19745b88b9481eb02d4069897f03e503ce04782330ed502f600180db0a25002e05e800a81df00b40dc405f85be017a076c4bd09f103861a980e0800f001c53340e98012244a06dc0db01c7015c3a240db851a036c3bc82cd00a2015452f85ab0d32118c22d88f102ee1dd206dcb9901a902963ab802d01b101c6052869900e20d4c1c880db0ed606545ca40db86a62ab40a640d9811e1daa052c77d014a0f643b540a5877216ac53780a481ab015434c40c5814a030e027804d0e8a2d8c34c40b3872225ba053c0430361020604080a3867221a203cc07912f50256164816281270a8448540898eae0f5c3a9407d8012005c0f7407387220e2c163406b82262d5409f813d0a7d003e0988093001e028c0358141008901ae007833505f60ba2007c00f044e035455e8a1f00f622ba007c09302620fb4079800f00e6038c0ee81e503d201f4022806d10fa036436f87830f2e1e6412c851905de01ac09e840c80fb038c0f2800f0582257c138818c80e7005c5b38044801f003c4db80a6801f024c098800f008a01b40e2400f801e01b427f400f80e6038c55e822501e603b407a800f03ca09640358901012a24dc5b9808880e7038c457807300fa13341768131002207a40ee809307da003c0b8819700d607240e682b3064e0ca41c180f7129201ba03ec13100220fb40f481e5115e097c049800f01860cbc039819700fa094403581c9039a25fc1548a1b15f60cc41c1835d00de076c1a7820b06ce036a03ec8af08f203cc0768131001e01f405982b103aa0d244d08b94814f024c09883ed01e6005c02282bf01d1024e053895d015e04c406280a300ae024a062c2a50189036e1ec873b0ec614343a88765026a1d82053c2a5014e031606a80af0262015c06d40a781de029c06240f791421d24583874e81df13340f481e5054a03cc00782ff162e07a40f280f310fa0964162806a81d30c840358196815f02bc03682a501aa13fa035c0f3001e01ac0e5895e81c703a4195895c81ab03cc19b80ee818b133419282e6814703cc43e8261014610aa049c2fd01261cd204cc3d70021023e1ec8010810b00440578085011e2e5c48d8b2b013102be00780f305f62c82051c9b7144a089c0f28b051649024e0078b6901e62c8417683ed005a1cdc28586cf124e226c051408f801e00440428b970126088c047809987620112047c199015e021e12c817d0345021602983d70d310046008874101060044042808e8107015c02240118efa021c06286970efa089c5c680110106011404c874b011e076421784b3173227ac30781ef081e1ddc054892f046a08dc166865915e6144456280eb01a6020425784b1081612aa04cc77d0132031434b83ef171a020c0228261128e2dac5cc87730eee0ad416689290a22014442185a6818b020c038c055008900460088070814b014402240718106011402885a680230044049807081071df404180878ea600b404c4083811e02943078a6f13522cac0418697145a208c32c80870466000c3a5851115e6034c146855703e50296052808f811e1d9a052c77d07b6056c3bd40838efa2dc4041409987be1d9a049c1eb0239023e1ef877c810f169c537804d0d2d02163a08a6f00a61a5a041c3db0ef5011e47d81a7010d000e00189e2808b1d7c1eb875a8063001c0028003800e0d1c022800302aa048c1b84003812602640b980030486076a001c093013205cc12e808504c20a14022800900060c2418e80590062212424d808f075a0292001c099010a000c04980c50106041402340c582be0262042c003012602140838099808a0d1c00389c902a2071c0924085814a024c1a3834d008a26c40018849010a026412583c302a1023e130825d063a0c2424c849d037a023c11f81a50851029612e825f05b1026613082850006001c0498849010a092c0dd86b511d60572023c34b01262d7c0b989a0808b0984142800304ba01140238099018a035404981731592082c071803b012605cc1308285142606ec32a837104aa070405281d881c70d340d48a1503b1035604c804503b606740eb800303c62d14128837116be2e1c05240c581aa0864107834b07ea031206ac1d703f60316130830e813302640fc817b03ad02661a6809903b607640ff80c502de05b2062c099162206cc0234099808e011404c81b3040e28440ce822904a2073a04cc003069a001c111821f04b202640be8a3f02d60354576404784be0d2c02281ab04c20a1402380550301011e07181e304ae0954128804504c20a1412d825f0e8e1d6423e80f706e2011c062828903ae07740528171031a227c15a8762814b024c0038a67014a28fa07bc261050a097c3ac825704a20d340e1899101ed) (ReplayFast.packedGroup 6 0x1c06a800904c201a40248a251132089c06581dd03e207ec0ac81ef046a08dc56280eb00f600141eb805b001a13aa024c049176501a606a80171766035400b805b800e0f5c065866880932264512820f044e0354093807d049a02a4506401b85ae001c00082a5005a0c640c74007800e006c00e8001054a0354004805500a219f4512889903ba07c40ac805b07ae170c0018526800f035400e800714e602d400082a50012049c028806900aa19f40018227171a0fbc512889903ba07c42ce889d141a04ec0248557155d01a606a800100d20074152800900aa19f411383ef144a22644f581dd03e205640f78065046a08dc56280eb0342032408082e706060302003c0d500020a9400483b100d2035400e8001001200b41138a25113227ac0ee81f103de05640288235046e1204003852a80d3035400082a5001200b403480730cfa02bc09b407380aa0002034c0d5003a0984539818300d2232c2a083d70a8501a606a801d030601a456e819900020a94004826113da232c1d8836115ba066400e80d5024e2e345128505158a077412c8171022e07341bf837d05120c8c48b88b280d30984465806480b7171c00185288037007400082a501aa002400d83d700aa014433e892f044e289444c89eb03ba01f40f88235046e056456280eb09b601ec426401b80b6007400d806903be035400e8001054a002402a80510cfa24bc44c81f102b22d2c2a183b909b901a600e8001005a20d43f682cd00a217f449783b90a9e24d4414405b81aa005c19680d5002e019c08c8000803b0354004802d07a2006e00080d500120a945cc83b080030354004801b003a016c000806280b7007406a80090002016c00e815b0029016e00e801b01aa016c059826100ca01a4465801480d3007406a80090001016e00e80d500122ecc00b800100d100e609f828b072e2d5c2318b230909007606a80090e1200e425a826110a20074200807300b600e413088cb096901ce06a801b14e600e400e81df05ea0f5c25a8bbb062a000c4d185db0412200202dc01d07ae18ba01cc01d01aa006c1eb8039035e1f0201cc01d01aa0f5c5dd83190ce6006c09e80250862109400b862f146a077c0698039062a2274050835303e2016c5b68b530bb5007606a801b003a1fdc09f8a730f7e005c3158025084a01cc2988a4f17760c64337407384c2214200ec0d5100e002400e8b6b044e289444c838b13d607740f887fd02b214c45b481ef125e000c11a87bf0bae01cc0bc82bb09860e6a00ec0d50036098400e862b002e1efc0c188cb0a61007606a80090cfa006c00e8531027a2eec02683190bae19bc012842515860ee43df4025888611345ad401d809a000c2eb401b803600b407e401b81aa002400d80010029006e016801b0fda0f6c0ad87ea803700b40ad81ec802b03540048391002a00741e84015803600940ab807714de00541ea83d7172601343664015802a1a941ed811a802b00542fd4077804a0c3a034c01b004a025c18740258036054c00d8b0d003e009412f831101862ca44a38329018a0fdc0bf8187012601a200ec02d003901263b785e8804b0e4406a80bb061e2cd45868a6b01d9006e00f801b0176006c012804900ee01e41eb823c80f301342e84077804a037c06d807680932cac03c83d7009a01242e840799656102403c888e804b009400d83d716c61aaa012c01b16c61ab200dcb63004a006c0588279061e01de1c8825f01aa17dc59580790aae095c1e78077080e0e0a03bc009024e0d7403b4025803602c459580250093102403c4025965603540048063000601e40fd81d70092077410b802501462bbc56682cb0606020413f8ad1082e118a03cc21f0446021a024c3011656087c06a800900c609e41c881d703de037406b82190546028c1658333060609fc236838101d9006e058801b019e0e4404a401b81aa006c02680b114de002403180490d4a26541c88a6f01aa0c4420480c316da068c0ca81f102e228045b08aa280372cac10f80d5016200240318391024e012400d829b15760b244ff807f15a205c4477819f03ae095c0f88aeb14022a8c061813d032a135a024c0d500120b244ff8079009102c603380d901c602c406d84a7161e035400480630722039c2fe84dd172604f431e89e116e210942f68b2d0ae1039e06a800900c60e441eb83db09b617ec09e863d13c22dc421285e9165a15ba058cb8d0162033a072c57d04661aca071cb0f01aa00240318059019e019c073804d07221a944ca89e116e2192c071842514d218f427740e381c60f5c35f818b165a13ca071c6bb09e204fc59640cf8722035400480cf049a094c57140d981b22d8c09480db872208ea06cc39107be0f640268b6b0d95035e1b081fb1705019e03380d91736036406b81090c85035e06c80d70c71036606b83d7065a042431d40d780ce03540048437027e035c44e812b0832111c23d8a0102e200b40cd846703ba28940eb80d5065a07ec06c86070c8a0f941bc828f0346015402684e081b30f5c3028055034618aa06bc06701aa002421b894d027e044c22281f1087e119401680d707ae189c06a8009086e07c409f894d0226111421f846501ae0f5c233832d0c462db449783030b92138a06bc02d0c52119c312892f065a06241fd8b6c81ab035c04c40cd844e0cdc078400192d2))) (q (q (ReplayFast.packedGroup 6 0xc0368001168500660008ba6802300dc00380e100020074005400d8012002e04c8007017e136400d81d900d2002c013800504c2275c00680110276053c097808b05962bc42158065176603fc00c4011800e052c008401b80360036003800b0296009c0fe80bf06ca00dc1a988550019006e26c81f703fa001c005814b04b2275c0f481dd000a018c5d98007017e136400280110276053c089843f08460066196868315820192006c8f7109a0034097809b159200dc0008a6f072500460038037079e155c1c1400d879e02aa005c00713ae155c0a44007801a001c036801900220f5c0054007805a001c00084ac801b003400cc4d9000e0b5a006c00d00da0262006c007005a00043c58781006e1e3c13080190b5e000c28b801b0e6e009c26c800d08561e4c36e8613028a271c3c8401b800200b43c58517052200dc004837704da1b7424381f113ee11140eb81dd00d500660038001005a1e043c580370f1a1e3c02c82bb00321cdc00486dd0b160a6200cc001005a001c26c86b8800f00d401084d9000e2c3c01c8bba800f00d426c8007003229bc1fe4019806a008402280010032009418b81f100360d8c003404584c20ed2012c203018e0c5a00dc02114de00d426c8931000e00041708053009e006c08680e50996265c2b1401984c200641d34021806a008426c80250fa60f6c012c025000e008402380630096000c022404b806e1f343e881350a51011e01a8007004209840068045809e171a01cc057000d00d601c8035017900e6008803580da001a012c025000e00d403684d9002100d6012800707ae01b426c8778804b009441983d7106d00961ea83db1069001e0008007006a00240374007804201fc00384d900f5001e000803900221e1c09f810f0002005c00387bb004a10945d181030cc2293c497851e8073000403b8001174e000401c83c9017a000409f83d700e60ae43ce804d14de1a8201cc0010f9e000c1eb8071002e18743328a350a45008601c80210002021c022873d0012018c1308078808b0084000803909b22d6201cc03900da011404180810021011601084d9008a29bc02986bc808b015c3fc83db0ff500e601080870bd6021c01080010b6601b426c85a48043021c01080450072011c02b806d0b4213642ee4047810e0084022803900da0a2c04e8335008e13640298574808f2e4c26884c8807300042da80390b36136425b4039801200e4031404580420114023800900220984006404780c6000c02384d900022e94032817500b5011e5398010808b00840238063009602145398081008902160008261004e1364215800307aa01940a2805b149a05d430d404b85160ad402588df07aa117c1f18a730006143c26c854a81030f5c042404784c2003400483d70149008604380210012026401b826109b200345ba4021806e021c000804700421e9c036876d104e13641ed88248043018c010828b14e6100c01b80010102014c39f40218516100c0138093115e0084044814500b6119c0568171084e111401e89f9011a07740ec88c5145a276c250409389b200dc5ba408989b200dc2a48546808f018c01b8001008e1e9c539873f09b22a643d84047808e01b40414047806e136402b80471001021e04384d900ea00dc41684d9006e20c2043c075006e021c000804f0e7d021e03a803700020024036806314e61e9a040c03700021a6c036869480eb013c4d48075066a00040c8407580ea013400083fe80ef0f5c3db40758576013402c8263006e0004027807705da09a422e84650d3a01d4028879905d60c0c13f82cb05920aaa03ac00100e901de027804d05d2000434e8075866a01443cc4073806e00043d9406183c20bdc20e8452808f0f6c3ff4037806e01b4023806100e60f6c1ea85fd009e00da030c03700da2e5403083fc80e700dc251803707ae013c2fd406194de01d40304037806e01be0008ba5008f136404c403780de01dc002800900022e945898a73174e0d5c01b8047032101be03b8009000a00040378ba714e62c4a037c06f000205a45d28077000a00241ab8905006e0a2401a813f004a11ac13d82cd00e501be000816900ee0dd40048127000a00b40378bb714e624cc5d3407b80022e9203bc07700f60ee403fc00101f101ee03b800100f62e9c07d8009000a000401a818300062d0a03dc07700b20014004800104c21b8c3c2807983062ce203bc00101f201dc0008bb7161a2e9203bc001028d01ce3db83d70f690016002802d000201b42564061804e0984215806100e6000419d831707120b0449681f703fa063403b8b0b070a0ea41a881d3159101de11c819303b10186000806080e709841c3836b01f6127c1a780271716000c24781b703ee05840e883bc800b001426c82d680d325fc4d4405b892211142334049803a2e52019c001003b01b45d2401b8066014c0278580801b009c45f40078002005c30c4005805a0222000c0d500020a9400483b1003a001406a80070002289444c80a903ba07c40ac805109d2000c2b7400581aa002400082a507620354002801b001a00740c1800f000e00041eb804900a215c2024c001054a098418c884f00c9003606a801b000e00040048127144a226411383ef173207c410780a903de093411a8a0d158a0684064812d05ce11341eb830308d620ec3404005803a) (ReplayFast.packedGroup 5 0x6c5cc8b6b071612fc00083df00a204842b88185060e2d34249402781aa00241d88024804300040058021097d009600084be8043007c005802100060f5c02880010bc50086000800308ea1fd2005c01f04be002a00fc001026500561688014801f00640168021071e009c01282f100ce0bbc1a4801f01aa00241ef805100aa06ac00785fc804b00841c580d5004e009430f845f107e137a010c0010042007c0138b6b07be0f7454a80551011008606a801f004200441b6800916d606ac02a802d803e133c013401f8042007c00840278042004400f8001004a03540108011001212fc02a898d005d008600080d500120c4c0138021051a035409e802d0af2297c494846308da0cf4210884b083200fc2cf8111025608341f3822b00c100b606a8027004200cc146802d04ca0cf421f859f07ce077409e811111ba04ac44a8447037e29ec17b8471085a017a019c28d01aa0084013802d04ca0cf416d813d08ca108c224827d007e04ac181833f01a2042c05c81f100660fc41a0403380022bbc262402d827a0a3422e846108ca108c224844504fa00fc095859f02220f9c19f809f017208341f8822b061a11640f0402780420a3406a8025114604f449388a508ba0cfc2118449007e2bfc09580b9041a08fc1f8830d03ea107c23b40258002047c06a402180020354004802500420a3452488a3027a249c18288a5075611742118449007e00f457f812b041a06f416e805d047e07d4048841b08a9009606a802505c628a2012c00101aa0024010c063071e06d40b283df11d203a402a870c803b0f7c05b4019800213fa008c0010175003600c800d003a00040108003002100860008558803b00043f9401987ba006200dc22713f6019c465834d16d50066006848d00060ebc000801180a20faa006c011003201b400d848d000201b412f88cb0019006e000825f0f46002c29d401980020064142876880330004142808e802300440008285169d0046000806d0f4a00041ee825f000a232c143400d800a1e92005c8cb000b0004002400780020a12002c165002900060008007001900060028001005a00ec04c8007800e136453780011776015c5d24007800a010419d4005800e002c0ed81d7000a0d9409c400d80020122002c09900da00045d2806d001a01cc002800900c6002c0ce81d7000e000406b807d0f12060c03a8523000616ea006c00500da0024031800b033a075c003803700020f5c3d7803301ae01f43c3818300ea147c00185b680170044005806d000200340b48005006e000403a81428023002c036801100310036005806d002200045d38005001a018c00581830016)) (q (ReplayFast.packedGroup 3 0x3600c800501aa005c00a8009001a19f4007838f04ba2e34077400f80020fbc5c6829701aa00240d68a25113207740f88159026500360028949002601540008020800b0004008801901aa00340078017000a12fc06a80090036005c1a48005022a0354004801b071e2634031401b96d6000406a8017000a059a007c0010007000c59a400d8002000c00f892f1669000e00c800f0005002e053802b00a2164a001c00b003e000c008800d0036133a011c3df07ba202200dc051004600c4094400d8022009400080230062014425340038016003400d8002804301342e9401b8ad6009a001c01f0016008401380010006) (q (ReplayFast.packedGroup 2 0x3406a801d0002001400c800d01aa005c00a800b0636033401180d5002e005400483b08017001400c89490026003400780d50012005c00a800b1292004c00880d50012005c0148067002a0f7c0c5801b076201441f7889909ba15c40f884388037000406a8017002a12fa008c25d10a1003e00c80430009) (ReplayFast.packedGroup 0 0x2001c04c400180da00040018019000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16941 : (runProg 6 (evenMask 217) (s16941,get4 s16941 0) p16941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h71 h73 h89 h104 h108 h122 h125 h127
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := (R u71 Z300 71)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u108 Z2473 108) 112)
  have u110 := (R u112 (R u108 Z2477 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s16941 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7811 u125 125),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u89 Z1399 89),(R u108 Z3086 108),Z7188⟩,⟨(R u71 Z346 71),Z1813,Z3793,(R Z7394 u125 125)⟩,⟨Z724,(R (R Z2187 u110 110) u122 122),Z6801,(R Z7538 u125 125)⟩,⟨Z1126,Z2678,Z6944,Z7643⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z7832 u125 125),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u89 Z1498 89),Z3351,Z7250⟩,⟨(R (R Z480 u2 2) u9 9),Z1860,Z4861,(R Z7433 u125 125)⟩,⟨(R Z932 u81 81),(R u112 (R u108 Z2273 108) 112),Z6827,(R Z7556 u125 125)⟩,⟨Z1148,Z2781,Z6963,(R Z7670 u122 122)⟩⟩,⟨⟨Z179,(R u96 Z1599 96),Z3491,(R Z7289 u125 125)⟩,⟨(R (R Z538 u3 3) u9 9),Z1960,Z5413,(R Z7480 u122 122)⟩,⟨Z995,(R u48 (R Z2471 u44 44) 48),(R Z6871 u122 122),(R Z7575 u122 122)⟩,⟨(R u96 Z1229 96),(R Z2839 u127 127),Z6994,(R Z7747 u125 125)⟩⟩,⟨⟨Z284,(R u113 (R u65 Z1705 65) 113),Z3641,(R Z7340 u122 122)⟩,⟨(R u5 Z620 5),Z2083,Z6756,Z7505⟩,⟨Z1041,(R u113 Z2603 113),(R Z6916 u125 125),Z7612⟩,⟨(R Z1330 u25 25),(R u57 Z2947 57),Z7018,(R Z7779 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7817 u125 125),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1403,(R u57 Z3106 57),Z7211⟩,⟨(R u71 (R Z350 u69 69) 71),Z1818,Z3813,Z7404⟩,⟨(R (R Z773 u80 80) u111 111),Z2205,(R Z6805 u125 125),(R Z7543 u122 122)⟩,⟨Z1131,(R u113 Z2713 113),Z6949,(R Z7651 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z7841 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1516 u125 125),Z3392,(R Z7264 u125 125)⟩,⟨Z502,Z1905,(R Z4951 u127 127),Z7455⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 (R u108 Z2280 108) 112),(R Z6847 u125 125),(R Z7561 u122 122)⟩,⟨(R u71 Z1177 71),Z2785,Z6969,(R Z7675 u122 122)⟩⟩,⟨⟨Z192,(R u96 Z1604 96),Z3500,Z7293⟩,⟨(R Z560 u73 73),(R (R Z1976 u104 104) u110 110),Z6715,(R Z7486 u122 122)⟩,⟨Z1019,(R u113 Z2511 113),(R Z6877 u125 125),Z7592⟩,⟨(R u96 Z1238 96),Z2870,Z7002,(R Z7753 u125 125)⟩⟩,⟨⟨(R Z294 u69 69),(R (R (R Z1737 u2 2) u33 33) u50 50),Z3647,(R Z7361 u125 125)⟩,⟨Z660,(R (R Z2134 u73 73) u121 121),(R Z6776 u122 122),(R Z7509 u122 122)⟩,⟨(R (R Z1089 u69 69) u81 81),(R u113 Z2613 113),Z6922,Z7616⟩,⟨(R u89 Z1339 89),Z2962,(R Z7024 u122 122),(R Z7788 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7824 u122 122),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1444 96),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128),(R Z7226 u125 125)⟩,⟨(R Z377 u7 7),Z1834,Z3861,Z7409⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u108 Z2218 108),(R Z6815 u122 122),Z7547⟩,⟨Z1140,(R u113 Z2726 113),Z6953,(R Z7657 u122 122)⟩⟩,⟨⟨⟨Z141,(R Z7848 u125 125),Z141,Z141⟩,(R u96 Z1548 96),Z3418,Z7273⟩,⟨(R Z509 u73 73),(R Z1923 u69 69),(R Z5035 u127 127),(R Z7467 u125 125)⟩,⟨Z971,(R u112 (R u108 Z2287 108) 112),(R Z6860 u122 122),(R (R Z7565 u122 122) u125 125)⟩,⟨(R u71 Z1186 71),Z2797,Z6975,Z7680⟩⟩,⟨⟨(R u5 (R u1 Z201 1) 5),(R u96 Z1645 96),Z3536,Z7318⟩,⟨Z565,Z2015,Z6721,Z7491⟩,⟨Z1027,(R u113 Z2549 113),(R Z6883 u125 125),Z7598⟩,⟨(R u96 Z1245 96),(R (R Z2891 u104 104) u128 128),(R Z7008 u125 125),(R Z7762 u125 125)⟩⟩,⟨⟨(R Z298 u69 69),Z1760,Z3715,Z7375⟩,⟨(R (R Z670 u69 69) u73 73),Z2145,(R Z6790 u122 122),Z7527⟩,⟨Z1095,(R u113 Z2617 113),(R Z6931 u125 125),(R Z7622 u125 125)⟩,⟨Z1360,(R u57 Z3015 57),Z7029,(R Z7800 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z7828,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1452 96),Z3328,(R Z7235 u122 122)⟩,⟨Z391,(R u108 Z1852 108),Z4028,(R Z7422 u125 125)⟩,⟨Z923,Z2231,Z6821,(R Z7551 u125 125)⟩,⟨Z1144,(R (R Z2757 u50 50) u53 53),(R Z6958 u125 125),(R Z7664 u122 122)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z7852 u122 122) u125 125),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u96 Z1558 96),Z3428,(R Z7280 u122 122)⟩,⟨Z522,Z1934,Z5317,(R Z7473 u125 125)⟩,⟨(R Z988 u81 81),(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z6866 u122 122),Z7570⟩,⟨(R u71 Z1194 71),Z2823,Z6980,(R Z7685 u122 122)⟩⟩,⟨⟨Z247,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3613,(R Z7329 u122 122)⟩,⟨Z605,(R (R Z2024 u104 104) u111 111),Z6726,(R Z7500 u125 125)⟩,⟨Z1036,(R u113 Z2555 113),Z6909,Z7605⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R u57 (R u49 Z2901 49) 57),Z7014,(R Z7773 u122 122)⟩⟩,⟨⟨(R u71 Z336 71),Z1765,Z3756,(R Z7380 u122 122)⟩,⟨(R (R Z719 u80 80) u110 110),(R u108 Z2164 108),Z6797,Z7532⟩,⟨Z1114,(R (R Z2652 u50 50) u51 51),Z6936,(R Z7629 u125 125)⟩,⟨(R u89 Z1389 89),(R Z3049 u121 121),(R Z7033 u125 125),Z7806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z7814 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u89 Z1400 89),Z3087,Z7196⟩,⟨(R u71 (R Z347 u69 69) 71),Z1814,Z3794,(R Z7395 u122 122)⟩,⟨(R u71 Z761 71),Z2189,Z6802,Z7539⟩,⟨Z1127,Z2679,(R Z6945 u125 125),Z7644⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7834 u122 122),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u89 Z1503 89),Z3352,(R Z7254 u122 122)⟩,⟨(R (R Z483 u2 2) u9 9),(R Z1867 u104 104),Z4911,(R Z7450 u122 122)⟩,⟨(R Z933 u81 81),(R u112 (R u108 Z2274 108) 112),(R Z6828 u125 125),(R Z7558 u122 122)⟩,⟨Z1161,Z2782,Z6964,Z7671⟩⟩,⟨⟨Z180,(R u96 Z1600 96),Z3495,(R Z7290 u122 122)⟩,⟨Z543,Z1969,(R Z5480 u127 127),(R Z7482 u125 125)⟩,⟨Z999,(R u113 Z2506 113),(R Z6873 u125 125),Z7576⟩,⟨(R u96 Z1232 96),Z2840,(R Z6998 u122 122),Z7750⟩⟩,⟨⟨Z285,Z1712,Z3642,Z7341⟩,⟨Z647,(R u57 Z2086 57),(R Z6761 u122 122),Z7506⟩,⟨Z1042,(R u113 Z2604 113),Z6917,Z7613⟩,⟨(R u89 Z1335 89),(R u57 Z2949 57),(R Z7019 u122 122),(R Z7781 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7820 u122 122),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1411,Z3109,Z7213⟩,⟨(R u71 (R Z352 u69 69) 71),Z1821,Z3821,Z7405⟩,⟨(R u48 (R u32 Z796 32) 48),Z2209,Z6806,Z7544⟩,⟨Z1133,(R u113 Z2714 113),Z6950,Z7654⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7845 u125 125),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1530 32),Z3395,(R Z7269 u122 122)⟩,⟨(R Z506 u73 73),(R Z1919 u69 69),Z5004,(R Z7458 u122 122)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 (R u108 Z2281 108) 112),(R Z6853 u122 122),Z7562⟩,⟨Z1178,Z2786,(R Z6970 u125 125),Z7676⟩⟩,⟨⟨Z193,(R u96 Z1606 96),Z3503,(R Z7304 u122 122)⟩,⟨(R Z561 u73 73),Z1977,Z6716,(R (R Z7487 u122 122) u125 125)⟩,⟨Z1022,(R u113 Z2513 113),Z6879,(R Z7594 u122 122)⟩,⟨(R u96 Z1241 96),Z2873,Z7004,(R Z7756 u122 122)⟩⟩,⟨⟨(R Z295 u69 69),Z1752,Z3649,(R Z7367 u122 122)⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z2135 u73 73) u121 121),(R Z6778 u125 125),Z7510⟩,⟨(R (R Z1091 u69 69) u81 81),(R u113 Z2614 113),Z6925,(R Z7617 u125 125)⟩,⟨(R u89 Z1341 89),Z2999,Z7025,(R Z7794 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7825,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1445 96),(R (R (R Z3208 u110 110) u125 125) u128 128),Z7229⟩,⟨(R u71 Z380 71),(R u108 Z1846 108),Z3866,(R Z7410 u125 125)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u108 Z2219 108),(R Z6817 u125 125),Z7548⟩,⟨Z1141,(R Z2731 u125 125),Z6955,Z7658⟩⟩,⟨⟨⟨Z158,(R Z7849 u122 122),Z158,Z158⟩,(R u96 Z1549 96),Z3420,Z7274⟩,⟨(R Z510 u73 73),Z1924,Z5078,Z7468⟩,⟨(R Z983 u81 81),(R u108 Z2292 108),Z6861,(R Z7566 u125 125)⟩,⟨(R u71 Z1188 71),Z2807,Z6976,(R Z7681 u125 125)⟩⟩,⟨⟨(R u5 (R u1 Z211 1) 5),(R u96 Z1648 96),Z3569,(R Z7319 u125 125)⟩,⟨Z567,(R u71 Z2016 71),Z6722,Z7494⟩,⟨Z1028,(R u113 Z2551 113),Z6902,(R Z7602 u122 122)⟩,⟨(R u96 Z1247 96),(R (R Z2892 u104 104) u128 128),Z7009,(R Z7766 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z1761,Z3719,(R Z7376 u125 125)⟩,⟨Z702,Z2154,(R Z6792 u125 125),(R Z7528 u122 122)⟩,⟨Z1101,Z2626,Z6932,(R Z7624 u122 122)⟩,⟨Z1380,(R (R Z3046 u121 121) u127 127),(R Z7030 u125 125),Z7801⟩⟩⟩,⟨⟨⟨⟨Z87,(R Z7829 u125 125),Z87,Z87⟩,(R u96 Z1456 96),Z3335,Z7236⟩,⟨(R (R Z405 u80 80) u104 104),(R u108 Z1853 108),Z4400,Z7429⟩,⟨Z926,Z2235,Z6822,Z7553⟩,⟨Z1145,(R (R Z2759 u50 50) u53 53),Z6959,Z7665⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),(R u96 Z1559 96),Z3430,(R Z7282 u125 125)⟩,⟨Z531,Z1943,Z5380,(R Z7476 u122 122)⟩,⟨Z989,(R (R (R Z2345 u110 110) u111 111) u125 125),Z6867,Z7571⟩,⟨Z1196,(R Z2834 u127 127),(R Z6981 u125 125),(R (R Z7686 u122 122) u125 125)⟩⟩,⟨⟨(R u5 Z249 5),(R u113 (R u65 Z1695 65) 113),Z3632,Z7330⟩,⟨(R u108 Z611 108),(R u48 Z2032 48),(R Z6728 u122 122),Z7502⟩,⟨Z1038,(R u113 Z2558 113),Z6910,(R Z7609 u122 122)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R u57 (R u49 Z2904 49) 57),(R Z7015 u125 125),Z7774⟩⟩,⟨⟨(R u71 Z343 71),(R (R (R Z1788 u3 3) u33 33) u51 51),Z3760,(R Z7382 u125 125)⟩,⟨(R (R Z720 u80 80) u110 110),(R u108 Z2166 108),Z6798,Z7534⟩,⟨Z1122,Z2675,Z6939,(R Z7630 u122 122)⟩,⟨(R u89 Z1390 89),(R (R Z3051 u121 121) u127 127),(R Z7034 u122 122),(R Z7807 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R Z7815 u122 122),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,(R u89 Z1401 89),(R u108 Z3088 108),(R Z7199 u122 122)⟩,⟨(R u71 (R Z348 u69 69) 71),Z1815,Z3799,(R (R Z7396 u122 122) u125 125)⟩,⟨(R u71 Z764 71),Z2203,(R Z6803 u122 122),Z7541⟩,⟨Z1128,Z2680,Z6946,Z7646⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u89 Z1504 89),Z3357,(R Z7256 u125 125)⟩,⟨Z497,Z1871,Z4927,Z7451⟩,⟨(R Z934 u81 81),(R u112 (R u108 Z2275 108) 112),Z6841,Z7559⟩,⟨(R Z1173 u7 7),Z2783,Z6965,(R Z7672 u125 125)⟩⟩,⟨⟨Z188,(R u96 Z1601 96),Z3496,(R (R Z7291 u122 122) u125 125)⟩,⟨Z544,(R (R Z1971 u104 104) u110 110),Z6267,(R Z7483 u122 122)⟩,⟨Z1005,(R u113 Z2507 113),(R Z6875 u122 122),(R Z7577 u125 125)⟩,⟨(R u96 Z1235 96),Z2841,Z6999,(R Z7751 u122 122)⟩⟩,⟨⟨Z286,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3644,(R Z7342 u125 125)⟩,⟨Z648,Z2110,(R Z6763 u125 125),Z7507⟩,⟨(R u5 Z1045 5),(R u113 Z2605 113),Z6918,Z7614⟩,⟨(R u89 Z1336 89),(R u57 Z2950 57),Z7020,(R Z7784 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7822 u125 125),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1419 32),Z3163,(R Z7214 u125 125)⟩,⟨Z353,Z1822,Z3823,Z7407⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z2212 u44 44),Z6811,(R Z7545 u125 125)⟩,⟨Z1137,(R u113 Z2719 113),Z6951,Z7655⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7846 u122 122),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1546 96),Z3399,Z7270⟩,⟨(R Z507 u73 73),(R Z1920 u69 69),Z5014,(R Z7460 u125 125)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 (R u108 Z2285 108) 112),(R Z6855 u125 125),(R Z7563 u125 125)⟩,⟨(R u71 Z1180 71),Z2787,Z6972,(R Z7677 u125 125)⟩⟩,⟨⟨(R u5 (R u1 Z199 1) 5),(R u96 Z1643 96),Z3505,(R Z7306 u125 125)⟩,⟨(R Z562 u73 73),Z1989,Z6717,(R Z7488 u125 125)⟩,⟨Z1023,(R u113 Z2516 113),(R Z6881 u122 122),Z7595⟩,⟨(R u96 Z1242 96),(R (R Z2887 u104 104) u128 128),(R Z7006 u122 122),(R Z7758 u125 125)⟩⟩,⟨⟨(R Z296 u69 69),Z1753,Z3651,(R Z7369 u125 125)⟩,⟨(R (R Z666 u69 69) u73 73),Z2136,Z6784,(R Z7511 u125 125)⟩,⟨(R (R Z1093 u69 69) u81 81),(R u113 Z2615 113),Z6927,Z7618⟩,⟨Z1350,Z3009,(R Z7026 u125 125),(R (R Z7795 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z7826 u125 125),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1450 96),Z3222,Z7231⟩,⟨(R u71 Z382 71),Z1847,Z3868,Z7418⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2229,Z6819,(R Z7549 u122 122)⟩,⟨Z1142,Z2734,(R Z6956 u122 122),(R Z7659 u125 125)⟩⟩,⟨⟨⟨Z160,(R (R Z7850 u122 122) u125 125),Z160,Z160⟩,(R u96 Z1556 96),Z3424,(R Z7275 u122 122)⟩,⟨Z512,Z1930,Z5198,(R Z7471 u122 122)⟩,⟨(R Z985 u81 81),Z2339,(R Z6862 u125 125),Z7568⟩,⟨(R u71 Z1190 71),(R (R Z2813 u51 51) u53 53),Z6978,(R Z7682 u122 122)⟩⟩,⟨⟨(R u5 (R u1 Z212 1) 5),(R u96 Z1649 96),Z3577,Z7323⟩,⟨Z593,(R u71 Z2019 71),Z6724,(R Z7498 u122 122)⟩,⟨Z1029,(R u113 Z2552 113),Z6903,Z7603⟩,⟨(R u89 Z1281 89),(R u57 (R u49 Z2895 49) 57),Z7010,(R (R Z7767 u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z1762,Z3722,Z7378⟩,⟨Z703,Z2156,Z6794,Z7529⟩,⟨Z1102,Z2628,Z6933,(R Z7626 u125 125)⟩,⟨(R Z1383 u25 25),(R (R Z3047 u121 121) u127 127),(R Z7031 u122 122),(R Z7802 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7830 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u96 Z1457 96),Z3337,(R Z7237 u125 125)⟩,⟨Z459,Z1854,Z4492,(R Z7431 u122 122)⟩,⟨(R Z930 u81 81),(R Z2241 u111 111),Z6823,(R Z7554 u122 122)⟩,⟨Z1146,Z2773,Z6961,(R Z7666 u125 125)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R u96 Z1560 96),Z3488,(R Z7284 u122 122)⟩,⟨(R (R Z533 u3 3) u9 9),Z1956,(R Z5381 u127 127),Z7477⟩,⟨Z992,(R u48 Z2359 48),(R Z6868 u125 125),Z7572⟩,⟨(R u32 Z1209 32),(R Z2835 u127 127),Z6992,(R Z7687 u125 125)⟩⟩,⟨⟨(R u5 Z250 5),(R u113 (R u65 Z1701 65) 113),Z3633,(R Z7331 u125 125)⟩,⟨(R Z612 u80 80),(R u48 Z2039 48),(R Z6730 u125 125),Z7503⟩,⟨Z1039,(R Z2574 u122 122),Z6912,Z7610⟩,⟨Z1307,(R u57 (R u49 Z2907 49) 57),Z7016,(R Z7775 u125 125)⟩⟩,⟨⟨(R u71 Z344 71),(R (R (R Z1789 u3 3) u33 33) u51 51),Z3761,(R Z7385 u122 122)⟩,⟨(R (R Z721 u80 80) u110 110),Z2171,Z6799,Z7535⟩,⟨Z1124,Z2676,Z6940,(R (R Z7631 u122 122) u125 125)⟩,⟨(R u89 Z1397 89),Z3052,(R (R Z7035 u122 122) u125 125),(R Z7809 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7816 u122 122) u125 125),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u89 Z1402 89),(R u108 Z3098 108),(R Z7201 u125 125)⟩,⟨(R u71 (R Z349 u69 69) 71),Z1817,Z3800,(R Z7397 u125 125)⟩,⟨(R u71 Z767 71),Z2204,Z6804,Z7542⟩,⟨Z1130,(R u113 Z2708 113),Z6947,(R Z7649 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7836 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u89 Z1509 89),Z3359,(R Z7262 u122 122)⟩,⟨Z501,Z1899,Z4942,(R Z7452 u125 125)⟩,⟨Z936,(R u112 (R u108 Z2279 108) 112),(R Z6845 u122 122),(R Z7560 u125 125)⟩,⟨Z1175,Z2784,(R Z6968 u122 122),Z7673⟩⟩,⟨⟨Z190,(R u96 Z1603 96),Z3498,(R Z7292 u125 125)⟩,⟨(R Z559 u73 73),(R Z1973 u104 104),(R Z6643 u122 122),(R Z7485 u125 125)⟩,⟨Z1016,(R u113 Z2509 113),Z6876,Z7590⟩,⟨(R u96 Z1236 96),Z2867,(R Z7000 u125 125),Z7752⟩⟩,⟨⟨Z289,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3645,Z7355⟩,⟨Z654,(R (R Z2133 u73 73) u121 121),Z6765,Z7508⟩,⟨Z1077,(R u113 Z2612 113),Z6919,(R Z7615 u122 122)⟩,⟨(R u89 Z1338 89),(R u57 Z2956 57),(R Z7021 u125 125),(R Z7786 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z7823,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1440 96),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128),(R Z7224 u122 122)⟩,⟨(R Z374 u7 7),Z1828,Z3854,(R Z7408 u122 122)⟩,⟨Z883,(R u108 Z2217 108),Z6814,Z7546⟩,⟨Z1138,(R u113 Z2720 113),Z6952,Z7656⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7847 u122 122) u125 125),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1547 96),Z3413,(R Z7271 u125 125)⟩,⟨(R Z508 u73 73),(R Z1922 u69 69),Z5034,(R Z7465 u122 122)⟩,⟨Z967,(R u112 (R u108 Z2286 108) 112),Z6857,(R Z7564 u122 122)⟩,⟨Z1185,Z2796,Z6973,(R Z7679 u122 122)⟩⟩,⟨⟨(R u5 (R u1 Z200 1) 5),(R u96 Z1644 96),Z3506,Z7316⟩,⟨(R Z564 u73 73),Z1994,Z6719,Z7489⟩,⟨Z1025,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R Z6882 u122 122) u125 125),(R Z7596 u125 125)⟩,⟨(R u96 Z1244 96),(R (R Z2890 u104 104) u128 128),Z7007,(R Z7760 u122 122)⟩⟩,⟨⟨(R Z297 u69 69),Z1759,Z3713,(R Z7374 u122 122)⟩,⟨(R (R Z669 u69 69) u73 73),Z2144,Z6787,Z7524⟩,⟨(R (R Z1094 u69 69) u81 81),(R u113 Z2616 113),(R Z6929 u122 122),(R Z7620 u122 122)⟩,⟨(R Z1359 u122 122),(R u57 Z3011 57),(R Z7028 u122 122),(R Z7796 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z7827 u122 122),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1451 96),Z3318,Z7232⟩,⟨(R u71 Z385 71),Z1848,Z3881,(R Z7420 u122 122)⟩,⟨Z920,Z2230,Z6820,Z7550⟩,⟨Z1143,Z2750,Z6957,Z7660⟩⟩,⟨⟨⟨Z161,(R Z7851 u125 125),Z161,Z161⟩,(R u96 Z1557 96),Z3427,(R Z7277 u125 125)⟩,⟨Z518,Z1931,Z5201,Z7472⟩,⟨(R Z986 u81 81),(R (R (R Z2342 u110 110) u111 111) u125 125),Z6865,Z7569⟩,⟨(R u71 Z1193 71),Z2820,(R Z6979 u122 122),(R Z7684 u125 125)⟩⟩,⟨⟨(R u5 (R u1 Z213 1) 5),(R u96 Z1652 96),Z3579,Z7325⟩,⟨(R u108 Z600 108),(R u71 Z2022 71),Z6725,Z7499⟩,⟨Z1030,(R u113 Z2554 113),Z6907,(R Z7604 u125 125)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R u57 (R u49 Z2898 49) 57),(R Z7013 u122 122),(R Z7768 u125 125)⟩⟩,⟨⟨(R u71 Z335 71),Z1763,Z3724,Z7379⟩,⟨Z705,(R Z2159 u44 44),Z6796,(R Z7530 u125 125)⟩,⟨Z1105,(R (R Z2651 u50 50) u51 51),Z6934,(R Z7627 u122 122)⟩,⟨(R u89 Z1388 89),(R (R Z3048 u121 121) u127 127),Z7032,(R Z7805 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z7831 u122 122) u125 125),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u89 Z1497 89),Z3339,Z7249⟩,⟨Z475,(R u108 Z1858 108),Z4744,Z7432⟩,⟨(R Z931 u81 81),(R u112 (R u108 Z2269 108) 112),(R Z6826 u122 122),Z7555⟩,⟨Z1147,Z2776,Z6962,Z7667⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),(R u32 Z1577 32),Z3489,(R Z7286 u125 125)⟩,⟨(R (R Z536 u3 3) u9 9),Z1957,Z5401,(R Z7478 u125 125)⟩,⟨Z993,(R u48 Z2406 48),Z6869,Z7573⟩,⟨(R u32 Z1215 32),Z2836,Z6993,(R Z7745 u122 122)⟩⟩,⟨⟨(R u5 Z251 5),(R u113 (R u65 Z1704 65) 113),Z3639,Z7336⟩,⟨Z618,(R u48 Z2045 48),Z6752,Z7504⟩,⟨Z1040,(R u113 Z2602 113),(R Z6914 u122 122),(R Z7611 u125 125)⟩,⟨Z1327,(R u57 (R u49 Z2910 49) 57),Z7017,Z7778⟩⟩,⟨⟨(R u71 Z345 71),(R (R (R Z1791 u3 3) u33 33) u51 51),Z3763,(R Z7389 u122 122)⟩,⟨(R (R Z723 u80 80) u110 110),(R u108 Z2177 108),Z6800,(R Z7536 u122 122)⟩,⟨Z1125,Z2677,(R Z6943 u122 122),(R Z7632 u125 125)⟩,⟨(R u89 Z1398 89),Z3054,(R Z7036 u125 125),Z7810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16941 ok16941)
