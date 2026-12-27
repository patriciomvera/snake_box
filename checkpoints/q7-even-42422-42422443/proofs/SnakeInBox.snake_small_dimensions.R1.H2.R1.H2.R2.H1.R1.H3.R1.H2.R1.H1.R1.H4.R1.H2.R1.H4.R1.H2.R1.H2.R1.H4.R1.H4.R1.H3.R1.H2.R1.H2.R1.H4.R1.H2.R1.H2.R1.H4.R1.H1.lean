import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s35938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1958111) (lf 8117540278809540624454) (lf 57349)) (node (lf 85837127663780156267462668) (lf 14227767331) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 9298276023513268551766) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 6567779561946705330196) (lf 1925351) (lf 1925351))) (node (node (lf 9740061023700435124228) (lf 3211559) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 30239724216359) (lf 6715299469142098378768) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682628) (lf 1004403883113906214) (lf 129757137682628) (lf 129757137682628)) (node (lf 15906726059) (lf 8707836061681529323540) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 3490135) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583637521) (lf 138548666662936) (lf 7583637521) (lf 7583637521)) (node (lf 102762089264516544363790356) (lf 122610042732624) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 765703201487142950) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282175639) (lf 927848735286345744) (lf 12282175639) (lf 12282175639)) (node (lf 11511308765289750265880) (lf 102266258800686) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 16711884953) (lf 846751502105542664) (lf 16711884953) (lf 16711884953)) (node (lf 16711884985) (lf 945857082321141816) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1335431) (lf 3187075) (lf 1098993765584617552) (lf 1335431)) (node (lf 8117414157133615890572) (lf 878304193596047406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687948871) (lf 1004421473286946824) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564517) (lf 8117333085738890510356) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3227955) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 9297915697060171284496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999912930287337614) (lf 1004406082942500914) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980484331) (lf 801730898994544676) (lf 16980484331) (lf 16980484331))) (node (node (lf 3422724115) (lf 3309923) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 8043744270026546003992) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 6051162634893771505672) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549875) (lf 9002812842170206535722) (lf 16980549875) (lf 16980549875))) (node (node (lf 84628054252200188107210772) (lf 878301993096364056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622809) (lf 116560715481146) (lf 16711622809) (lf 16711622809)) (node (lf 8191345281055680184474) (lf 8117540244724680163336) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 909830484191166524) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 4630814725) (lf 4630814725)) (node (lf 1826959) (lf 927848738104918074) (lf 1826959) (lf 1826959)) (node (lf 1777863) (lf 1004392886789505044) (lf 1777863) (lf 1777863)) (node (lf 2023655) (lf 8707691946493453205524) (lf 2023655) (lf 2023655))) (node (node (lf 15944059559947) (lf 3506491) (lf 15944059559947) (lf 15944059559947)) (node (lf 11342766217) (lf 9150512881256066826256) (lf 11342766217) (lf 11342766217)) (node (lf 133605361361107) (lf 1062972119954849848) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194319) (lf 7969840206738331500580) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 3375481) (lf 1220629) (lf 1220629)) (node (lf 16443187365) (lf 117658213859356) (lf 16443187365) (lf 16443187365)) (node (lf 47834326425623) (lf 6936714436824497684488) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896951) (lf 9002857882564526833714) (lf 7986896951) (lf 7986896951))) (node (node (lf 7969822186296669536392) (lf 878301993364799516) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126003273486450858) (lf 136353804124246) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832853205) (lf 9002749775282748817420) (lf 14832853205) (lf 14832853205)) (node (lf 139105067245805) (lf 7969885260326791331908) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 9597689991) (lf 9597689991)) (node (lf 319523) (lf 1117009268907638868) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 1004396186398179364) (lf 15772278987) (lf 15772278987)) (node (lf 16711983273) (lf 7748524305053594992660) (lf 16711983273) (lf 16711983273))) (node (node (lf 5301739535) (lf 3195211) (lf 5301739535) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 8043483061248158040088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 1099000917779185732) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753663541484) (lf 909817290051633188) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268876933) (lf 3473791) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 116559507521576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901719) (lf 6789203534629336137736) (lf 8120901719) (lf 8120901719)) (node (lf 70926621122649) (lf 9003074055346641010738) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12550627467) (lf 963877533915988008) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 9298113889528636407886) (lf 516155) (lf 516155)) (node (lf 1585337443753328672) (lf 7748515293456293724172) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 9335178535360133824700) (lf 9002956971651933814852) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548869) (lf 8658067569) (lf 990902974870585418) (lf 548869)) (node (lf 103914386186381) (lf 14631329882) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 1004384089891045384) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 738671708118220820) (lf 1990891) (lf 1990891))) (node (node (lf 9731907719) (lf 3326247) (lf 9731907719) (lf 9731907719)) (node (lf 88859811084653856798556166) (lf 6198808649475800924176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 122606687223846) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 6789149506826970382372) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435957261) (lf 3490139) (lf 5435957261) (lf 5435957261)) (node (lf 167133283942416) (lf 7896026202248525037592) (lf 167133283942416) (lf 167133283942416)) (node (lf 119311307530389) (lf 1004421478253002834) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727597867109) (lf 882796791798988838) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12282159239) (lf 1080953530431176720) (lf 12282159239) (lf 12282159239)) (node (lf 12416639129) (lf 119858445107246) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278171) (lf 882780299124572168) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389615707) (lf 1098979471933440056) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1062970465587003472) (lf 1335443)) (node (lf 221199) (lf 981891932828155950) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 1004384090159480844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876165) (lf 7305712375291212873748) (lf 1876165) (lf 1876165))) (node (node (lf 5033517067) (lf 3359031) (lf 5033517067) (lf 5033517067)) (node (lf 22542605918217) (lf 113259361976336) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965263) (lf 122607492530226) (lf 7583965263) (lf 7583965263)) (node (lf 16980484325) (lf 7231952429390097743908) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570453523) (lf 3244397) (lf 5570453523) (lf 5570453523)) (node (lf 12416606357) (lf 9150566928849641881624) (lf 12416606357) (lf 12416606357)) (node (lf 9003002018649834406084) (lf 630578719991365640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641205973) (lf 882798990822244394) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 119307280507029) (lf 963859940656201752) (lf 119307280507029) (lf 119307280507029)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 6789068428839538032652) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 945859281344397372) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 10000375941) (lf 10000375941)) (node (lf 2214830097) (lf 1080971125435793466) (lf 2214830097) (lf 2214830097)) (node (lf 14564237449) (lf 846758098034458644) (lf 14564237449) (lf 14564237449)) (node (lf 16577781959) (lf 7748479269057321205780) (lf 16577781959) (lf 16577781959))) (node (node (lf 1206980094371930122) (lf 3178821) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 828755251310133384) (lf 8855391997673941401616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410953375891) (lf 1004418178241675324) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 7453367401470543560740) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443220117) (lf 138548935098396) (lf 16443220117) (lf 16443220117)) (node (lf 12618104419557713690646) (lf 738665111048454152) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130803) (lf 9002893911361545863218) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 963877533110681628) (lf 1946378259) (lf 1946378259)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 7231925394598193938444) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719085) (lf 909834882237677636) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 11208351879) (lf 11208351879)) (node (lf 1368227) (lf 1117010368419266646) (lf 1368227) (lf 1368227)) (node (lf 129206509461643) (lf 1004410480049553444) (lf 129206509461643) (lf 129206509461643)) (node (lf 2039977) (lf 7969903248337021779988) (lf 2039977) (lf 2039977))) (node (node (lf 5301985295) (lf 3539279) (lf 5301985295) (lf 5301985295)) (node (lf 3154436111) (lf 7895963151853741735960) (lf 3154436111) (lf 3154436111)) (node (lf 64327135158293) (lf 1004421477447696454) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 945846087204864036) (lf 7986896979) (lf 7986896979))) (node (node (lf 14295474325) (lf 116561319460899) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 136350717116456) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 6936804508817045258248) (lf 5973385241) (lf 5973385241)) (node (lf 13872496543863466033208) (lf 7748515317645549535288) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 17248526521) (lf 9150566958536455831630) (lf 17248526521) (lf 17248526521)) (node (lf 876645) (lf 7748542315054057996300) (lf 876645) (lf 876645)) (node (lf 1007679) (lf 9003002007648207601732) (lf 1007679) (lf 1007679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1056881) (lf 8117513259410799607882) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 16107724912) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940565910645915652) (lf 828737102455177224) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 8707601874500905631764) (lf 1990819) (lf 1990819))) (node (node (lf 9731907717) (lf 3260715) (lf 9731907717) (lf 9731907717)) (node (lf 127005338443943) (lf 7822122127965194256400) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523106831) (lf 1062972118746890278) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930667) (lf 8707610890496253411364) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 88520417976457) (lf 3408225) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920815357025861650) (lf 7822347312344609701912) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134704470319301) (lf 1099000918718709842) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936103172250681444) (lf 891803991053746214) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13745439023113) (lf 1135014318145765392) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 102266795671606) (lf 16711622839) (lf 16711622839)) (node (lf 67626072629275) (lf 9002893888271801679880) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980599027) (lf 7305793462074738245692) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 9002984000946279481426) (lf 1409359877)) (node (lf 1319063) (lf 878304194132918326) (lf 1319063) (lf 1319063)) (node (lf 13893165191) (lf 1004403881369075724) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 6936804515414115024916) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3178809) (lf 11476770955) (lf 11476770955)) (node (lf 3825541157) (lf 131951059927056) (lf 3825541157) (lf 3825541157)) (node (lf 1513271052884099088) (lf 1099000916571226162) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584211023) (lf 7748461263454904713252) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 16443220147) (lf 92369446043676) (lf 16443220147) (lf 16443220147)) (node (lf 9003002018649834291348) (lf 6124985639985762959368) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549845) (lf 8117540263416377835562) (lf 16980549845) (lf 16980549845))) (node (node (lf 101715094446217) (lf 1080971123154092056) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550600218) (lf 136353267253326) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 9002677717688710758412) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 1098981670956695612) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 13221666949) (lf 13221666949)) (node (lf 270353) (lf 963883583041880142) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 122605479264276) (lf 1663051) (lf 1663051)) (node (lf 1974503) (lf 7305793440084505690132) (lf 1974503) (lf 1974503))) (node (node (lf 10537246859) (lf 3293509) (lf 10537246859) (lf 10537246859)) (node (lf 10994736881380117200906) (lf 9150548910053085855760) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206032956583854226) (lf 1004413780731969604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1974385) (lf 8707745998485074772004) (lf 1974385) (lf 1974385))) (node (node (lf 10182981044251920580612) (lf 3416479) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098981675520901268) (lf 9298113862040845713436) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9076798002144061571270) (lf 9002749773083725561864) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 945853783786258482) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107127827) (lf 1135014318951071772) (lf 6107127827) (lf 6107127827)) (node (lf 16980091067) (lf 9298113876334496874550) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 7305739392490930634764) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527069) (lf 9002920942854914785348) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 13356032135) (lf 13356032135)) (node (lf 1315073083908046852) (lf 1135026965952036954) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13624713357) (lf 1004418176631062564) (lf 13624713357) (lf 13624713357)) (node (lf 7315742795) (lf 972858889278717972) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892722831) (lf 3227987) (lf 13892722831) (lf 13892722831)) (node (lf 96218677297294) (lf 100065759117336) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327403610181) (lf 1099000917913403462) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332147) (lf 1098968476817162276) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910035) (lf 9663963152) (lf 1677910035) (lf 1677910035)) (node (lf 1107986675685277846) (lf 8855364989270316662824) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14564384981) (lf 828737103596027912) (lf 14564384981) (lf 14564384981)) (node (lf 16712130777) (lf 9002893914660080746552) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143888187405) (lf 12214255651) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750106329248) (lf 8855419056655101018196) (lf 140750106329248) (lf 140750106329248)) (node (lf 942187) (lf 1062926485121794060) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 9002920943954426413126) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1335429) (lf 17249018097) (lf 9003002010946742485066) (lf 1335429)) (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613957) (lf 1004411577682149384) (lf 1613957) (lf 1613957)) (node (lf 7852630117) (lf 7748380189865518874644) (lf 7852630117) (lf 7852630117))) (node (node (lf 10268844169) (lf 3211569) (lf 10268844169) (lf 10268844169)) (node (lf 6715398561535624495238) (lf 92368640737296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920481182758518798) (lf 1004418177033715754) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1639378441399517284) (lf 8707628904894762926116) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 87970662170764) (lf 3514795) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550824083) (lf 8043735262827291246616) (lf 12550824083) (lf 12550824083)) (node (lf 134705007239381) (lf 1062972122370768988) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104933028083) (lf 1098969576328790054) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48929945329673) (lf 10939990040) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515673) (lf 119858981978166) (lf 1515673) (lf 1515673)) (node (lf 121510733439179) (lf 990866690986868744) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 7453376421863937851452) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 9003002018643323879512) (lf 2483134469)) (node (lf 1269903) (lf 981891933365026870) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 1004418175020449804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927751) (lf 828743700665794580) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624369291) (lf 3326265) (lf 13624369291) (lf 13624369291)) (node (lf 92919941079177) (lf 6863008529720864587792) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020455122562727954) (lf 1004413779926663224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449927727) (lf 7231970443788607258660) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 3309941) (lf 12013756563) (lf 12013756563)) (node (lf 12685090981) (lf 100066027552796) (lf 12685090981) (lf 12685090981)) (node (lf 48934106587159) (lf 7969660047360073564168) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147507) (lf 828760193340211250) (lf 8121147507) (lf 8121147507))) (node (node (lf 119309428007049) (lf 878294296783290396) (lf 119309428007049) (lf 119309428007049)) (node (lf 103916399583387) (lf 131955623329876) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820701) (lf 7305649320498383061004) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672658419804) (lf 9003002003250161090620) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617319431) (lf 3326229) (lf 2617319431) (lf 2617319431)) (node (lf 10805780625) (lf 1135020368882270286) (lf 10805780625) (lf 10805780625)) (node (lf 12175328513094792527882) (lf 1004423673115541524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1892521) (lf 7969876226739257507860) (lf 1892521) (lf 1892521))) (node (node (lf 702640716170477700) (lf 3260743) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 9298239956233342550032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972369477) (lf 1004418178778546244) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584194641) (lf 7748524313849688014884) (lf 7584194641) (lf 7584194641))) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 95668786282536) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 7969741112153366380552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 1098976173398556722) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 13087604776) (lf 12550643867) (lf 12550643867)) (node (lf 1548445) (lf 7896161339924160348238) (lf 1548445) (lf 1548445)) (node (lf 1827023) (lf 846753701128798220) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 1062957271447371844) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13745036271621) (lf 3260709) (lf 13745036271621) (lf 13745036271621)) (node (lf 11342749829) (lf 1135039060579942512) (lf 11342749829) (lf 11342749829)) (node (lf 15906611397) (lf 1062972118612672548) (lf 15906611397) (lf 15906611397)) (node (lf 7181262891) (lf 7969939277134040809492) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706439) (lf 3539285) (lf 13892706439) (lf 13892706439)) (node (lf 1071952929991475342) (lf 117657945423896) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 51132995510293) (lf 1004423676739420234) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 8707836070477622345764) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659603) (lf 878297594512916496) (lf 5838659603) (lf 5838659603)) (node (lf 31339772715033) (lf 9150539916047970631720) (lf 31339772715033) (lf 31339772715033)) (node (lf 136903762043033) (lf 8707691939896383438856) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712114361) (lf 9002902921859335503928) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569869) (lf 12483584058) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 8855419057754612645974) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8117540246923703418892) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 1062958370958999622) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 90117) (lf 1153058960071049438) (lf 9003002008747719229510) (lf 90117)) (node (lf 85837127663781805736230924) (lf 14227767363) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630403) (lf 9298276037806919712880) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 6789140490831622602772) (lf 1990887) (lf 1990887))) (node (node (lf 9740061028098481635332) (lf 3227943) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 30239321546759) (lf 7600743184681767469072) (lf 30239321546759) (lf 30239321546759)) (node (lf 120959836651660) (lf 1004406082137194534) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943819) (lf 9002983966861419020308) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973581) (lf 3211609) (lf 1140973581) (lf 1140973581)) (node (lf 167128854757392) (lf 7895990173451506008088) (lf 167128854757392) (lf 167128854757392)) (node (lf 102762974726248130400632852) (lf 122610311200848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 9002812839971183280166) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 954870333050617872) (lf 14429659287) (lf 14429659287)) (node (lf 1405189058262794264) (lf 113261375242286) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117012018962530456) (lf 7969840191345168711688) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 9445854497302812229816) (lf 972878680488017976) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597575) (lf 3195139) (lf 990910671452045392) (lf 1597575)) (node (lf 270363) (lf 927848737299611694) (lf 270363) (lf 270363)) (node (lf 47834057990151) (lf 1004423672310235144) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 9002776801278559600660) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3277107) (lf 1006739467) (lf 1006739467)) (node (lf 1384489) (lf 95667175669776) (lf 1384489) (lf 1384489)) (node (lf 1071978770998050958) (lf 1004410480989077554) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104396091621) (lf 7748434241857140441124) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5570207763) (lf 3342691) (lf 5570207763) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 8855401009271242670104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 6789032397843495747592) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 7231952432688632627242) (lf 16443662549) (lf 16443662549))) (node (node (lf 84628054252200188107210760) (lf 878304192119652376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 119859250413626) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 8707836055084459556872) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298289549712696230074) (lf 7748542341442337062972) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 9463472261) (lf 9463472261)) (node (lf 999887088542466190) (lf 954870335869190202) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14564253833) (lf 1004393986301149204) (lf 14564253833) (lf 14564253833)) (node (lf 1892551) (lf 9002839851673342902292) (lf 1892551) (lf 1892551))) (node (node (lf 15944059559941) (lf 3522875) (lf 15944059559941) (lf 15944059559941)) (node (lf 101716168319113) (lf 9298086833846011674640) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410819158163) (lf 1099000916973879352) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194287) (lf 8117414159328276348964) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496403) (lf 3424633) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443187349) (lf 119857237147676) (lf 16443187349) (lf 16443187349)) (node (lf 12618104419557713788998) (lf 7231862342004387381256) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798647) (lf 7305793456577180106802) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822190145161576584) (lf 878304192388087836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126003273486450842) (lf 136354072559706) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053766869) (lf 747674509326467084) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067245789) (lf 8117459212916736180292) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 10134560903) (lf 10134560903)) (node (lf 352291) (lf 1135023667417153620) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 1004400584444756004) (lf 13893197963) (lf 13893197963)) (node (lf 1876137) (lf 8117459186528457113620) (lf 1876137) (lf 1876137))) (node (node (lf 3154239499) (lf 3244363) (lf 3154239499) (lf 3154239499)) (node (lf 1433647) (lf 9297861658262689251352) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 1004413780866187334) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 7748542328248197529636) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107957927) (lf 117659019165736) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401625) (lf 7231925392399170682888) (lf 5973401625) (lf 5973401625)) (node (lf 66528305946681) (lf 846777890384609336) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 981891932425502760) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 8043744299713359953998) (lf 516151) (lf 516151)) (node (lf 1585337443753263136) (lf 7969876222341210996748) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 9445872510601273245884) (lf 8117540277710028996676) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 90119) (lf 1056893) (lf 1062960569982255178) (lf 90119)) (node (lf 88521223348365) (lf 16107044899) (lf 88521223348365) (lf 88521223348365)) (node (lf 1459221260487139394) (lf 1004392885984198664) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1925315) (lf 7748371182666264117268) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325703) (lf 3162411) (lf 92919001325703) (lf 92919001325703)) (node (lf 88859811120682653817520134) (lf 85771570872336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 1004418176765280294) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 747687703466000420) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435957257) (lf 3244381) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 8043600154838469885976) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 1004423677276291154) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 7748515307749944885286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642887) (lf 1080971122617221136) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 131953073193006) (lf 16711622839) (lf 16711622839)) (node (lf 67626206978075) (lf 7969876220142187741192) (lf 67626206978075) (lf 67626206978075)) (node (lf 8389615675) (lf 9002956965054864048184) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 3293443) (lf 1098999263142838352) (lf 1597587)) (node (lf 188431) (lf 1080971124630487086) (lf 188431) (lf 188431)) (node (lf 12027736550504384708614) (lf 1004392886252634124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876133) (lf 7748434233061047418900) (lf 1876133) (lf 1876133))) (node (node (lf 80396297311661228071944203) (lf 3424567) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3825541159) (lf 116557896908816) (lf 3825541159) (lf 3825541159)) (node (lf 5436465169) (lf 1004418177570586674) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399416036) (lf 7305739405685070168100) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16443187379) (lf 9298140881439586730008) (lf 16443187379) (lf 16443187379)) (node (lf 8117540287063797563540) (lf 7969624018563054534664) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114405) (lf 7969876238833885413418) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715094462601) (lf 963877532842246168) (lf 101715094462601) (lf 101715094462601)) (node (lf 33539064487979) (lf 116562057658446) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869909) (lf 7231790286609372577804) (lf 6241869909) (lf 6241869909)) (node (lf 68727732019261) (lf 972880879511273532) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 11074117765) (lf 3457297) (lf 11074117765) (lf 11074117765)) (node (lf 270365) (lf 1116999922454822970) (lf 270365) (lf 270365)) (node (lf 1613961) (lf 1004410478975811604) (lf 1613961) (lf 1613961)) (node (lf 16577781927) (lf 7969840197942238478356) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206980094170578948) (lf 3195205) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1400875) (lf 9150539902853831098384) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 1004421476776607804) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040911023) (lf 882795692287361060) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182728842672787832836) (lf 3219847) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443023509) (lf 8043708243428550230044) (lf 16443023509) (lf 16443023509)) (node (lf 119311441748167) (lf 7969732104954111623176) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 891810588123512882) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378251) (lf 981891931620196380) (lf 1946378251) (lf 1946378251)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353237) (lf 801717704855011340) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719069) (lf 7748542345840383574084) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 13355835527) (lf 13355835527)) (node (lf 1400995) (lf 1135024766928781398) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 1004411579561197604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664420122792) (lf 8117477200926966628372) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 9731956875) (lf 3211601) (lf 9731956875) (lf 9731956875)) (node (lf 96218744414351) (lf 8855193843688383250456) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076869) (lf 1004423676470984774) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255332403) (lf 972867685371740196) (lf 8255332403) (lf 8255332403))) (node (node (lf 14295408773) (lf 878285499884830736) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418983) (lf 138549740404776) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426865689) (lf 7231952413996934955016) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872528070710259286072) (lf 7969876246530466807864) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 15944730714125) (lf 11678277678) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248526497) (lf 9150666037728258162766) (lf 17248526497) (lf 17248526497)) (node (lf 942181) (lf 945832893065330700) (lf 942181) (lf 942181)) (node (lf 974959) (lf 9003074065242245660740) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1106053) (lf 17249050873) (lf 9002956974950468698186) (lf 1106053)) (node (lf 121506572181645) (lf 16643981347) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565910645915652) (lf 1004403881100640264) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1597603) (lf 9002749779680795328532) (lf 1597603) (lf 1597603))) (node (node (lf 92919001325701) (lf 3309867) (lf 92919001325701) (lf 92919001325701)) (node (lf 100616656707719) (lf 8043483056850111528976) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 1099000915765919782) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930661) (lf 6789167521225479897124) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 720655664502898824) (lf 3440993) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550856883) (lf 7896134288639582126104) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1004423677678944344) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724918087124272316500) (lf 909818389563260966) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 31337759301653) (lf 878287699444989976) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107875993) (lf 113261912113206) (lf 101717107875993) (lf 101717107875993)) (node (lf 12765561280206010400794) (lf 891787498379329544) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16980599019) (lf 882808886426894396) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 9003002015344788996178) (lf 2483101701)) (node (lf 1319055) (lf 927848737836482614) (lf 1319055) (lf 1319055)) (node (lf 15503909063) (lf 1004410478438940684) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 7231952420594004721684) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3211577) (lf 13624254603) (lf 13624254603)) (node (lf 2751766537) (lf 136349106503696) (lf 2751766537) (lf 2751766537)) (node (lf 1728595) (lf 1004406083345154104) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 7969822192339821985828) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 12013838485) (lf 7822176177757792567324) (lf 12013838485) (lf 12013838485)) (node (lf 1761367) (lf 6789068426640514777096) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 9003001993354556440618) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307280490633) (lf 1116976278524944408) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916399648939) (lf 138552290541646) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398294557) (lf 6125057699778824273932) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 8117513251714218213436) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13221798021) (lf 3227925) (lf 13221798021) (lf 13221798021)) (node (lf 10805813401) (lf 981897981551394894) (lf 10805813401) (lf 10805813401)) (node (lf 58829979639883) (lf 1004418175557320724) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175128745) (lf 7453367392674450538516) (lf 16175128745) (lf 16175128745))) (node (node (lf 9731940485) (lf 3342661) (lf 9731940485) (lf 9731940485)) (node (lf 102816082649227) (lf 9150566924451595370512) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 107757508788287) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7584211053) (lf 9002893903664964468772) (lf 7584211053) (lf 7584211053))) (node (node (lf 10182981046450943836164) (lf 3441021) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098979476094877844) (lf 8043744272225569259548) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 8191327264458147414166) (lf 6789149491433807593480) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 972875381953134642) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 11274616867) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 9150548930943806783542) (lf 12685107357) (lf 12685107357)) (node (lf 1135028616763703452) (lf 828739302619283468) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527037) (lf 945863679390908484) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7305658333200028598407) (lf 3178789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1315106069458231330) (lf 1117024659922944112) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15906611403) (lf 972867685371600932) (lf 15906611403) (lf 15906611403)) (node (lf 7315742763) (lf 990873288056635412) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3277139) (lf 11745222795) (lf 11745222795)) (node (lf 130853629149350) (lf 102264782405656) (lf 130853629149350) (lf 130853629149350)) (node (lf 48933972254741) (lf 122609103142986) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 7969939285930133831716) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910023) (lf 10939924496) (lf 1677910023) (lf 1677910023)) (node (lf 1107986675685179542) (lf 7896161319033439420456) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311441764505) (lf 7748461248061741924360) (lf 119311441764505) (lf 119311441764505)) (node (lf 16712130745) (lf 891813886658396216) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537050976269) (lf 12215148598) (lf 33537050976269) (lf 33537050976269)) (node (lf 17181409440) (lf 9150566961834990714964) (lf 17181409440) (lf 17181409440)) (node (lf 876579) (lf 1098955282677628940) (lf 876579) (lf 876579)) (node (lf 2105583) (lf 945864778902536262) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1597573) (lf 2105593) (lf 972892974139195472) (lf 1597573)) (node (lf 8117414157133615939732) (lf 16912769148) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14295801989) (lf 1004413776705437704) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 9002758786880050085908) (lf 7315693637) (lf 7315693637))) (node (node (lf 11342585993) (lf 3244337) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707362447522) (lf 6862945479326081286160) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 1004423674591936554) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639378441600868452) (lf 6789203550022498926628) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 87970662170760) (lf 3539297) (lf 87970662170760) (lf 87970662170760)) (node (lf 16308986035) (lf 8855392002071987912728) (lf 16308986035) (lf 16308986035)) (node (lf 121510599237781) (lf 1099000919389798492) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905641320661) (lf 9002956955159259398182) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 48932092846101) (lf 10201096216) (lf 48932092846101) (lf 48932092846101)) (node (lf 2039993) (lf 131953610063926) (lf 2039993) (lf 2039993)) (node (lf 138003542139091) (lf 1062924286098538504) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 891816085681651772) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 9003074076237361938520) (lf 4630618117)) (node (lf 1826971) (lf 1080971125167358006) (lf 1826971) (lf 1826971)) (node (lf 14564253893) (lf 1004421473555382284) (lf 14564253893) (lf 14564253893)) (node (lf 7986798663) (lf 7748461254658811691028) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624500363) (lf 3359035) (lf 13624500363) (lf 13624500363)) (node (lf 11342766245) (lf 9297978747454954586128) (lf 11342766245) (lf 11342766245)) (node (lf 120410953392339) (lf 122607895183416) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449731119) (lf 7305757420083579682852) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 3342709) (lf 14161240211) (lf 14161240211)) (node (lf 12685090965) (lf 102265050841116) (lf 12685090965) (lf 12685090965)) (node (lf 65426915254343) (lf 9002677715489687502856) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147495) (lf 7748461271151486107698) (lf 8121147495) (lf 8121147495))) (node (node (lf 6789122479188201341064) (lf 10940022812) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001394393259) (lf 136353669906516) (lf 138001394393259) (lf 138001394393259)) (node (lf 8389369885) (lf 738667310071709708) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658288700) (lf 7453376426261984362564) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764803079) (lf 3375385) (lf 4764803079) (lf 4764803079)) (node (lf 1319065) (lf 963886881576763476) (lf 1319065) (lf 1319065)) (node (lf 12175328519691862294538) (lf 1062972117538930708) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712081637) (lf 8117450179329202356244) (lf 16712081637) (lf 16712081637))) (node (node (lf 1171471) (lf 3293511) (lf 1171471) (lf 1171471)) (node (lf 1053944579064422562) (lf 85772107743256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327403610195) (lf 1004421477313478724) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323242064) (lf 7969885242734605287460) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10537312403) (lf 3383707) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796967) (lf 100066832859176) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 8117315064743311228936) (lf 1777753) (lf 1777753)) (node (lf 9150697582724241866934) (lf 9002956961756329164850) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 878297596123529256) (lf 14698127515) (lf 14698127515)) (node (lf 2072765) (lf 8043735292514105196622) (lf 2072765) (lf 2072765)) (node (lf 6241853521) (lf 7969840193544191967244) (lf 6241853521) (lf 6241853521)) (node (lf 9445872513900345131196) (lf 1098986069003206724) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 22541666230281) (lf 22541666230281)) (node (lf 15369314469) (lf 1135043458626453624) (lf 15369314469) (lf 15369314469)) (node (lf 14832672909) (lf 1099000915631702052) (lf 14832672909) (lf 14832672909)) (node (lf 16040960235) (lf 8117513229723985657876) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892968591) (lf 3359063) (lf 13892968591) (lf 13892968591)) (node (lf 3154452497) (lf 119856968712216) (lf 3154452497) (lf 3154452497)) (node (lf 64327672045589) (lf 1098989367538040895) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 9002983975657512042532) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 878301992559493136) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 9298113868637915480104) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885013) (lf 9002839845076273135624) (lf 16711885013) (lf 16711885013)) (node (lf 136905641107641) (lf 909828285167910968) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127537679366701088780) (lf 13087752250) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 581699) (lf 9150566962934502342742) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 8707836057283482812428) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 1098987168514834502) (lf 2056415) (lf 2056415)))))) (node (node (node (node (node (lf 155653) (lf 2105473) (lf 945866977925791818) (lf 155653)) (node (lf 86322065875085) (lf 14228676692) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 122606552866852) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 7231862348601457147924) (lf 1892547) (lf 1892547))) (node (node (lf 9740061028098951421958) (lf 3260711) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 56628540153895) (lf 7895891089861657165840) (lf 56628540153895) (lf 56628540153895)) (node (lf 129755929673868) (lf 1004410480183771174) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943787) (lf 9003001981259928535060) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140957193) (lf 3359067) (lf 1140957193) (lf 1140957193)) (node (lf 1369155862459121680) (lf 9150368770466037219352) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 121510599237843) (lf 129757338239056) (lf 121510599237843) (lf 121510599237843)) (node (lf 68727597867123) (lf 828753596270444582) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12282159251) (lf 963877532305375248) (lf 12282159251) (lf 12282159251)) (node (lf 1515703) (lf 116559910174766) (lf 1515703) (lf 1515703)) (node (lf 1794139) (lf 8117414143935113560072) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 990893079265935416) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204363) (lf 3219847) (lf 1062968266563715152) (lf 1204363)) (node (lf 270359) (lf 954870335063883822) (lf 270359) (lf 270359)) (node (lf 12027736550504854511682) (lf 1062972116733624328) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941733) (lf 6789203541226405904404) (lf 1941733) (lf 1941733))) (node (node (lf 2885787659) (lf 3309875) (lf 2885787659) (lf 2885787659)) (node (lf 2751782949) (lf 100065222246416) (lf 2751782949) (lf 2751782949)) (node (lf 1071978770998018190) (lf 1004411580500721714) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177957) (lf 8707664933691781955620) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570224147) (lf 3178861) (lf 5570224147) (lf 5570224147)) (node (lf 12685090995) (lf 9150548914451132366872) (lf 12685090995) (lf 12685090995)) (node (lf 134705007206549) (lf 6936606350433440595976) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 828755795293700138) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 84628054252200188107194376) (lf 927848735823216664) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622825) (lf 131953878499386) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029609626) (lf 9002983960264349253640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 8117477222917199183932) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3260685) (lf 10000343173) (lf 10000343173)) (node (lf 1318945) (lf 963877535123947578) (lf 1318945) (lf 1318945)) (node (lf 1630345) (lf 1004400583371014164) (lf 1630345) (lf 1630345)) (node (lf 1892519) (lf 7305757411287486660628) (lf 1892519) (lf 1892519))) (node (node (lf 9887580933094851559428) (lf 3350935) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416524453) (lf 7896161305839299887120) (lf 12416524453) (lf 12416524453)) (node (lf 133604958691475) (lf 1004410481660166204) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040943823) (lf 8707709969688055742500) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190509587) (lf 3449251) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684927125) (lf 131951865233436) (lf 12684927125) (lf 12684927125)) (node (lf 12617969311018801217558) (lf 7305649318299359805448) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 7986667575) (lf 882803388868755506) (lf 7986667575) (lf 7986667575))) (node (node (lf 7969822190145161560200) (lf 927848736091652124) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126003273486385306) (lf 138553095848026) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16980353243) (lf 765688907835981836) (lf 16980353243) (lf 16980353243)) (node (lf 139105067180253) (lf 8707755023276515573828) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 11208302727) (lf 11208302727)) (node (lf 417827) (lf 981902379597906006) (lf 417827) (lf 417827)) (node (lf 15772377291) (lf 1004403882979688484) (lf 15772377291) (lf 15772377291)) (node (lf 2040049) (lf 9002902902068126203924) (lf 2040049) (lf 2040049))) (node (node (lf 5301723147) (lf 3359055) (lf 5301723147) (lf 5301723147)) (node (lf 3154468903) (lf 92369177608216) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158341) (lf 122608834707526) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 7969903257133114802212) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295441557) (lf 3539327) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 119858042454056) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882073) (lf 801715505831755784) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872528070710259515480) (lf 7305793459875714990136) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698373275) (lf 1080971124227833896) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 8855401038958056620110) (lf 516143) (lf 516143)) (node (lf 1585337443484827680) (lf 891789697402585100) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 1056887) (lf 8707836088069808390212) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 155655) (lf 8658034801) (lf 1098989367538090058) (lf 155655)) (node (lf 121506840682645) (lf 16107462768) (lf 121506840682645) (lf 121506840682645)) (node (lf 1459212463387459588) (lf 1004393985495842824) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925283) (lf 7969732111551181389844) (lf 1925283) (lf 1925283))) (node (node (lf 10268778631) (lf 3195179) (lf 10268778631) (lf 10268778631)) (node (lf 100617059377319) (lf 6715317483540607893520) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028331806795) (lf 1004421475300212774) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224444023324234301610) (lf 7969741127546529169444) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82209907356971112272592904) (lf 3318163) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 63225878470707) (lf 7896044216647034552344) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206611) (lf 1062972121699680338) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306045013) (lf 7969876236634862157862) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14429905047) (lf 1116999919636250640) (lf 14429905047) (lf 14429905047)) (node (lf 12416639145) (lf 136351119769646) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 8117450172732132589576) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255332443) (lf 8707836081472738623544) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 1099008059235991632) (lf 7158066364012550996100)) (node (lf 10551816850932691550222) (lf 1116999921649516590) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 14430101703) (lf 1004393985764278284) (lf 14430101703) (lf 14430101703)) (node (lf 16443613413) (lf 8117369114535909539860) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3506487) (lf 9597722763) (lf 9597722763)) (node (lf 2751782921) (lf 117657408552976) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434513) (lf 1004421476105519154) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 7453313358275015016484) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3342701) (lf 10134659219) (lf 10134659219)) (node (lf 12685041829) (lf 9150666008041444212760) (lf 12685041829) (lf 12685041829)) (node (lf 9002984002601856041108) (lf 8117197971152999383048) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114389) (lf 972870983906623530) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954912905) (lf 981891931351760920) (lf 88520954912905) (lf 88520954912905)) (node (lf 94902964506261946789871642) (lf 117661569302606) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389369947) (lf 666609716033650700) (lf 8389369947) (lf 8389369947)) (node (lf 70926889558125) (lf 990895278289190972) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221601413) (lf 3391763) (lf 13221601413) (lf 13221601413)) (node (lf 2214797329) (lf 1135014320964337722) (lf 2214797329) (lf 2214797329)) (node (lf 1777801) (lf 1004411578487455764) (lf 1777801) (lf 1777801)) (node (lf 15503777959) (lf 8117414150532183326740) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206980094371930116) (lf 3227973) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 32438747488267) (lf 9298113855443775946768) (lf 32438747488267) (lf 32438747488267)) (node (lf 8043744303020015894674) (lf 1062972120223285308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040714415) (lf 7748515306650433257508) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980732527781374738436) (lf 3375485) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 846777896962130068) (lf 8855364982673246896156) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 135804250415315) (lf 8117306057544056471560) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 9002902918560800620594) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 1080971123422527516) (lf 3959660571) (lf 3959660571)) (node (lf 1548475) (lf 9150548926545760272430) (lf 1548475) (lf 1548475)) (node (lf 14832803997) (lf 9002812825677532119052) (lf 14832803997) (lf 14832803997)) (node (lf 141304224653533) (lf 7969903274725300846660) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208417415) (lf 3440927) (lf 11208417415) (lf 11208417415)) (node (lf 1466531) (lf 1080983770423492698) (lf 1466531) (lf 1466531)) (node (lf 14832722117) (lf 1004413778584485924) (lf 14832722117) (lf 14832722117)) (node (lf 1925227) (lf 9002920916466635718676) (lf 1925227) (lf 1925227))) (node (node (lf 9731956871) (lf 3244369) (lf 9731956871) (lf 9731956871)) (node (lf 131403384971431) (lf 9150341748868272947224) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672078421) (lf 1062972120894373958) (lf 64327672078421) (lf 64327672078421)) (node (lf 7718199347) (lf 990882084149657636) (lf 7718199347) (lf 7718199347))) (node (node (lf 7822122132367603810436) (lf 878287698908119056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 828762948696850582) (lf 7822347321140702724136) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8120901657) (lf 7305739390291907379208) (lf 8120901657) (lf 8120901657)) (node (lf 13872528070710125068344) (lf 8117450199120411656248) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 33537051025429) (lf 11677491246) (lf 33537051025429) (lf 33537051025429)) (node (lf 12617973920) (lf 9298239990318203011150) (lf 12617973920) (lf 12617973920)) (node (lf 876647) (lf 972854491232206860) (lf 876647) (lf 876647)) (node (lf 14093889000144529899582) (lf 909835981749305414) (lf 14093889000144529899582) (lf 14093889000144529899582))))) (node (node (node (node (lf 1138821) (lf 17249050865) (lf 8117540281008563880010) (lf 1138821)) (node (lf 121508719730837) (lf 16644333688) (lf 121508719730837) (lf 121508719730837)) (node (lf 1745093) (lf 1004406080123928584) (lf 1745093) (lf 1745093)) (node (lf 8929278100447367282850) (lf 6789149498030877360148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778629) (lf 3326251) (lf 10268778629) (lf 10268778629)) (node (lf 100617059360903) (lf 8855139796094808195088) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 1004400584847409194) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639371844329750628) (lf 765702101975515172) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 720655664502898824) (lf 3473761) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12282388627) (lf 9150512885654113337368) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319253) (lf 1062972122102333528) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936101522781798484) (lf 972868784883367974) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 18143619751945) (lf 878294296514854936) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297241) (lf 116560447045686) (lf 136901614297241) (lf 136901614297241)) (node (lf 12765696388745191374874) (lf 909801896888844296) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16980599003) (lf 7748515319844572790844) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 9003074072938827055186) (lf 4630585349)) (node (lf 1826977) (lf 954870335600754742) (lf 1826977) (lf 1826977)) (node (lf 14430036103) (lf 1004411577950584844) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 7305739396888977145876) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3277113) (lf 11476787339) (lf 11476787339)) (node (lf 31338833158153) (lf 138548129792016) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 1004410481391730744) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449960527) (lf 8117396144929766834212) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013723795) (lf 3178869) (lf 12013723795) (lf 12013723795)) (node (lf 16443138213) (lf 9297915703657241051164) (lf 16443138213) (lf 16443138213)) (node (lf 48934106587207) (lf 7231790284410349322248) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040563618513108) (lf 7231952437086679138354) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 119309428007061) (lf 1116999920173121560) (lf 119309428007061) (lf 119309428007061)) (node (lf 103916399648923) (lf 117661971955796) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 6789140486433576091660) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 9002956967253887303740) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 7231862348606289805445) (lf 3277077) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10805813393) (lf 1080977173353726030) (lf 10805813393) (lf 10805813393)) (node (lf 50033081278475) (lf 1004421474092253204) (lf 50033081278475) (lf 50033081278475)) (node (lf 2040039) (lf 882786896194338836) (lf 2040039) (lf 2040039))) (node (node (lf 10537279629) (lf 3162439) (lf 10537279629) (lf 10537279629)) (node (lf 129205167055019) (lf 9298140877041540218896) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 122608700489796) (lf 1744981) (lf 1744981)) (node (lf 7584211025) (lf 7453376408669798318116) (lf 7584211025) (lf 7584211025))) (node (node (lf 10182981046451145187332) (lf 3506557) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1098981675118133396) (lf 9150548916650155622428) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9076798002144061571222) (lf 7231871349203642138632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 990889780731052082) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 11275624488) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 9150548933142830039098) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 7969822179145682452492) (lf 1827035) (lf 1827035)) (node (lf 139104664395965) (lf 972885277557784644) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 10773348921001831055364) (lf 1117024662070427760) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832722061) (lf 1004421475165995044) (lf 14832722061) (lf 14832722061)) (node (lf 7449960523) (lf 1062930883168305172) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706443) (lf 3293523) (lf 13892706443) (lf 13892706443)) (node (lf 130853629149326) (lf 113259898847256) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327403610133) (lf 1004418179181199434) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 9002956954059747770404) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 9664225296) (lf 3691192343) (lf 3691192343)) (node (lf 1107986125593821334) (lf 8043735271623384268840) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885015) (lf 7969822176946659196936) (lf 16711885015) (lf 16711885015)) (node (lf 17249018101) (lf 7969885253729721565240) (lf 17249018101) (lf 17249018101))) (node (node (lf 51129237020685) (lf 12214362166) (lf 51129237020685) (lf 51129237020685)) (node (lf 17181376672) (lf 9298140914424935563348) (lf 17181376672) (lf 17181376672)) (node (lf 106994141370981130044981282) (lf 7969939272735994298380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 972886377069412422) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1138823) (lf 2105585) (lf 990907372917112912) (lf 1138823)) (node (lf 8117414157133615939724) (lf 16913031292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14295801989) (lf 122604673957896) (lf 14295801989) (lf 14295801989)) (node (lf 7315693605) (lf 6789167512429386874900) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342651529) (lf 3326257) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 7600815242275805528080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 1099000916034355242) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 7231925407792333471780) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 87970662154376) (lf 3162467) (lf 87970662154376) (lf 87970662154376)) (node (lf 16308920467) (lf 9150539907251877609496) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 1099008066416705644) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712114419) (lf 8117540261217354580006) (lf 16712114419) (lf 16712114419))) (node (node (lf 48932092846089) (lf 13087473688) (lf 48932092846089) (lf 48932092846089)) (node (lf 12416524441) (lf 136351656640566) (lf 12416524441) (lf 12416524441)) (node (lf 121510733373595) (lf 1098953083654373384) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 7748524327043827548220) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483200005) (lf 3522827) (lf 2483200005) (lf 2483200005)) (node (lf 1237135) (lf 1116999922186387510) (lf 1237135) (lf 1237135)) (node (lf 1630405) (lf 1004423672578670604) (lf 1630405) (lf 1630405)) (node (lf 6912794663) (lf 7969822183543728963604) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716168335497) (lf 7822347307946563190800) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605092925651) (lf 1004418177973239864) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194347) (lf 7453331372673524531236) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161436819) (lf 3252619) (lf 14161436819) (lf 14161436819)) (node (lf 16443220153) (lf 113260167282716) (lf 16443220153) (lf 16443220153)) (node (lf 48934106488855) (lf 6125057697579801018376) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 9002839868166017318962) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969714099905612644488) (lf 13087506460) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001260109995) (lf 138552693194836) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718556701) (lf 7748371178268217606156) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 891820483728162884) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4764917767) (lf 3424537) (lf 4764917767) (lf 4764917767)) (node (lf 1319057) (lf 981901280086278228) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 1099000914557960212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974501) (lf 8707745989688981749780) (lf 1974501) (lf 1974501))) (node (node (lf 1140973575) (lf 3342663) (lf 1140973575) (lf 1140973575)) (node (lf 1053937981793255562) (lf 7822122132363240767512) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972369429) (lf 1004423676336767044) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194349) (lf 8707755005684329529380) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295408787) (lf 3408255) (lf 14295408787) (lf 14295408787)) (node (lf 30239992635415) (lf 102265856147496) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 6789167505832317108232) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 9002983983354093436978) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 878301994170105896) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 8855392031758801862734) (lf 16980091037) (lf 16980091037)) (node (lf 1585337443753328720) (lf 7305793435686459179020) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 9445872513900345000124) (lf 7969939303522319876164) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1026913085091496068) (lf 5756068777307456864272) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906414733) (lf 1004396186532397094) (lf 15906414733) (lf 15906414733)) (node (lf 16846266603) (lf 9002956945263654748180) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600842263877932630150) (lf 3408215) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583686697) (lf 131951596797976) (lf 7583686697) (lf 7583686697)) (node (lf 64327135043605) (lf 1099000918181838922) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 8707854084876131860516) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 878304191582781456) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 9150548923247225389096) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564368537) (lf 7231970428395444469768) (lf 14564368537) (lf 14564368537)) (node (lf 17249018073) (lf 7969903268128231079992) (lf 17249018073) (lf 17249018073))) (node (node (lf 85837127663781805736280084) (lf 13825761358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 9298140915524447191126) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 9002983962463372509196) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 8117513257211776352326) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 286725) (lf 8658067577) (lf 972888576092667978) (lf 286725)) (node (lf 121506572230805) (lf 14362894422) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 1004379691844468744) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 7305649324896429572116) (lf 1892515) (lf 1892515))) (node (node (lf 9740061028098951421956) (lf 3309863) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 56628540137479) (lf 9150269686876188377104) (lf 56628540137479) (lf 56628540137479)) (node (lf 129757137633420) (lf 1004413778718703654) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846250187) (lf 9003074038853966594068) (lf 16846250187) (lf 16846250187))) (node (node (lf 44531361882121) (lf 3391835) (lf 44531361882121) (lf 44531361882121)) (node (lf 167133283991568) (lf 7600878297068635340824) (lf 167133283991568) (lf 167133283991568)) (node (lf 134704738771155) (lf 134155384815696) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528306159701) (lf 7969822193439333613606) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429642899) (lf 981891930814890000) (lf 14429642899) (lf 14429642899)) (node (lf 12416639145) (lf 117659421818926) (lf 12416639145) (lf 12416639145)) (node (lf 51133398278219) (lf 8707709954294892953608) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 1062950674377605176) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1597579) (lf 3260675) (lf 1098997064119550032) (lf 1597579)) (node (lf 221207) (lf 963877534318641198) (lf 221207) (lf 221207)) (node (lf 12027664488512300269574) (lf 1099000913752653832) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007269) (lf 7231925398996240449556) (lf 2007269) (lf 2007269))) (node (node (lf 5033271307) (lf 3326259) (lf 5033271307) (lf 5033271307)) (node (lf 31338833174565) (lf 102264245534736) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 1004413779524010034) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 9002812838871671652388) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570256915) (lf 3195245) (lf 5570256915) (lf 5570256915)) (node (lf 12416606373) (lf 9298122867041077215256) (lf 12416606373) (lf 12416606373)) (node (lf 134704470204565) (lf 7231754255613330292744) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980582645) (lf 7969822195638356869162) (lf 16980582645) (lf 16980582645))) (node (node (lf 84122774184073) (lf 954870333587488792) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622809) (lf 136351925076026) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956382669815962) (lf 6051198665889813790732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 9002920938456868274236) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 11074084997) (lf 11074084997)) (node (lf 2214830105) (lf 981891933633462330) (lf 2214830105) (lf 2214830105)) (node (lf 1777861) (lf 1004403881905946644) (lf 1777861) (lf 1777861)) (node (lf 16040911015) (lf 7453331363877431509012) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206973497100812292) (lf 3547567) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11342749833) (lf 8043735258429244735504) (lf 11342749833) (lf 11342749833)) (node (lf 133605361377491) (lf 891816085010505788) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943791) (lf 7305793448880598712356) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496389) (lf 3506553) (lf 15944596496389) (lf 15944596496389)) (node (lf 16443220133) (lf 136349911810076) (lf 16443220133) (lf 16443220133)) (node (lf 12618104419557713788950) (lf 7453223270889304653832) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113038991888536552793096246) (lf 7748515314347014651954) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1269787) (lf 954870333855924252) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 136355548954736) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853149) (lf 6789203536828359393292) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180221) (lf 9002902928456405270596) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 13355786375) (lf 13355786375)) (node (lf 1351843) (lf 1080981571400237142) (lf 1351843) (lf 1351843)) (node (lf 14698504331) (lf 1004406082002976804) (lf 14698504331) (lf 14698504331)) (node (lf 1974441) (lf 7748542319452104507412) (lf 1974441) (lf 1974441))) (node (node (lf 5301723143) (lf 3457359) (lf 5301723143) (lf 5301723143)) (node (lf 3154468879) (lf 7822176175558769311768) (lf 3154468879) (lf 3154468879)) (node (lf 46734814781461) (lf 1004418178912763974) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 9002920925262728740900) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537312389) (lf 1597475) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 131952670539816) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 9002812823478508863496) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950812216) (lf 882806687403638840) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8043618171440365453450) (lf 1116999921246863400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685090977) (lf 9150548944137946316878) (lf 12685090977) (lf 12685090977)) (node (lf 843877) (lf 909804095912099852) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 9002983993249698086980) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 155659) (lf 1056889) (lf 7969939306820854759498) (lf 155659)) (node (lf 103914654638221) (lf 16107044931) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221259480481796) (lf 1004400582565707784) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990851) (lf 8117306064141126238228) (lf 1990851) (lf 1990851))) (node (node (lf 11342520455) (lf 3244331) (lf 11342520455) (lf 11342520455)) (node (lf 96218610196615) (lf 7600761199080276983824) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028331806791) (lf 1004423674323501094) (lf 61028331806791) (lf 61028331806791)) (node (lf 1941613) (lf 8117315080136474017828) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3375457) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920813158002606098) (lf 9150422813661565763608) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330785941) (lf 1098993765584617535) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 9002893904764476096550) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1253401) (lf 1134996725959720976) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 138550143057966) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 8707745983091911983112) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255135803) (lf 9003002001051137835064) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 872488965) (lf 3350935) (lf 8117540285406610391122) (lf 872488965)) (node (lf 1319067) (lf 1135014320159031342) (lf 1319067) (lf 1319067)) (node (lf 15503843527) (lf 1004400582834143244) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 9002812830075578630164) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403029131) (lf 3522871) (lf 10403029131) (lf 10403029131)) (node (lf 31338833174537) (lf 119856431841296) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965201) (lf 1062972119552196658) (lf 7583965201) (lf 7583965201)) (node (lf 7584211047) (lf 828752496758816804) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 12685041813) (lf 9298275989428408090648) (lf 12685041813) (lf 12685041813)) (node (lf 9003002017000365523092) (lf 6051198663690790535176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549861) (lf 990885382684540970) (lf 16980549861) (lf 16980549861))) (node (node (lf 119307817394325) (lf 1080953530968047640) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124558541550665754) (lf 131955220676686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869853) (lf 7969660049559096819724) (lf 6241869853) (lf 6241869853)) (node (lf 70926889558077) (lf 1062952873400860732) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11074183301) (lf 3178773) (lf 11074183301) (lf 11074183301)) (node (lf 270361) (lf 954876383787122766) (lf 270361) (lf 270361)) (node (lf 118760544960648) (lf 1004413777510744084) (lf 118760544960648) (lf 118760544960648)) (node (lf 16712081639) (lf 9002857866071852417044) (lf 16712081639) (lf 16712081639))) (node (node (lf 9731940491) (lf 3260741) (lf 9731940491) (lf 9731940491)) (node (lf 10994736874783047434250) (lf 8855401004873196158992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929188018558074372242) (lf 1004411581708681284) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8855513644349823500462) (lf 7969876235535350530084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046451145187346) (lf 3391869) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1098981675520901284) (lf 8043735265026314502172) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 135804116164807) (lf 8707601867903835865096) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 9002920932959310135346) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 1116999920441557020) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 9298239972726016966702) (lf 12685107357) (lf 12685107357)) (node (lf 139103053717661) (lf 7231952416195958210572) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224653501) (lf 8117477227315245695044) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 13355901063) (lf 13355901063)) (node (lf 1351717) (lf 1117012567442522202) (lf 1351717) (lf 1351717)) (node (lf 15906463941) (lf 122606553006116) (lf 15906463941) (lf 15906463941)) (node (lf 7449976939) (lf 945837291111841812) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745239183) (lf 3162451) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971407) (lf 95667712540696) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076821) (lf 1098987168514752575) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577896691) (lf 1062939679261327396) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 878294295977984016) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277862) (lf 7896134297435675148328) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12691900403601495457816) (lf 7453313342881852227592) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16712130805) (lf 8707746009480191049784) (lf 16712130805) (lf 16712130805))) (node (node (lf 33537051025421) (lf 13087653934) (lf 33537051025421) (lf 33537051025421)) (node (lf 17181409464) (lf 9150548947436481200212) (lf 17181409464) (lf 17181409464)) (node (lf 942183) (lf 990868890010124300) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 7748542346939895201862) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1204357) (lf 2105597) (lf 9002983996548232970314) (lf 1204357)) (node (lf 121508719730829) (lf 16643981379) (lf 121508719730829) (lf 121508719730829)) (node (lf 1876165) (lf 1004410478170505224) (lf 1876165) (lf 1876165)) (node (lf 1876069) (lf 7231871355800711905300) (lf 1876069) (lf 1876069))) (node (node (lf 11342520453) (lf 3178801) (lf 11342520453) (lf 11342520453)) (node (lf 127005875364007) (lf 9150287701274697891856) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920481182758551566) (lf 1004410480452206634) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1639378441600868458) (lf 7969759141945038684196) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 79724123619464) (lf 3490145) (lf 79724123619464) (lf 79724123619464)) (node (lf 16308953267) (lf 7896161310237346398232) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237829) (lf 1099000919121363032) (lf 121510599237829) (lf 121510599237829)) (node (lf 13724936103172250566740) (lf 990883183661285414) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 31337759285257) (lf 10200834072) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515689) (lf 117659958689846) (lf 1515689) (lf 1515689)) (node (lf 12765696388745191309338) (lf 972852292208951304) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980598971) (lf 8117450201319434911804) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1409392645) (lf 3260681) (lf 8707854113463434182744) (lf 1409392645)) (node (lf 1269911) (lf 963877534855512118) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 122604942393356) (lf 118211393151111) (lf 118211393151111)) (node (lf 15369543845) (lf 7453313349478921994260) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3309881) (lf 11476885643) (lf 11476885643)) (node (lf 3825541129) (lf 9297942718657935556624) (lf 3825541129) (lf 3825541129)) (node (lf 102158438002440724053245970) (lf 1004411580903374904) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449927759) (lf 8707691955289546227748) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 3277173) (lf 14161207443) (lf 14161207443)) (node (lf 16443138197) (lf 95667980976156) (lf 16443138197) (lf 16443138197)) (node (lf 65426915254355) (lf 666607517010395144) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 7305739413381651562546) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349897) (lf 1135014318682636312) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001394393267) (lf 119860995244116) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369941) (lf 6936714439023520940044) (lf 8389369941) (lf 8389369941)) (node (lf 68726792364093) (lf 8117540273311982485564) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1105927) (lf 3293461) (lf 1105927) (lf 1105927)) (node (lf 1319069) (lf 1117005970372755534) (lf 1319069) (lf 1319069)) (node (lf 12175256455500754599946) (lf 990873288056496148) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16711999657) (lf 7748515297854340235284) (lf 16711999657) (lf 16711999657))) (node (node (lf 10537246853) (lf 3211591) (lf 10537246853) (lf 10537246853)) (node (lf 129205167022219) (lf 9150666003643397701648) (lf 129205167022219) (lf 129205167022219)) (node (lf 51133264076883) (lf 945863679390810175) (lf 51133264076883) (lf 51133264076883)) (node (lf 8657969261) (lf 891802891542118436) (lf 8657969261) (lf 8657969261))) (node (node (lf 10268876947) (lf 3539325) (lf 10268876947) (lf 10268876947)) (node (lf 1098981675520786580) (lf 9298140883638609985564) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 9076798002144061472918) (lf 747672310303211528) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 1062947375842721842) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 11274838056) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 9150566947541339553850) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 9002839847275296391180) (lf 1827031) (lf 1827031)) (node (lf 139104127525053) (lf 990899676335702084) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13745036271623) (lf 3227941) (lf 13745036271623) (lf 13745036271623)) (node (lf 1315106069256880132) (lf 1135039058432458864) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15906463885) (lf 1004423674189283364) (lf 15906463885) (lf 15906463885)) (node (lf 8255266891) (lf 1098959680724140052) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222791) (lf 3424597) (lf 11745222791) (lf 11745222791)) (node (lf 130853629116558) (lf 116558433779736) (lf 130853629116558) (lf 130853629116558)) (node (lf 64327672045637) (lf 1004421477716131914) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 8117540260117842952228) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838675991) (lf 13087408144) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 8855392010868080934952) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 8117396129536604045320) (lf 14564384921) (lf 14564384921)) (node (lf 16712114393) (lf 8707755016679445807160) (lf 16712114393) (lf 16712114393))) (node (node (lf 51131384569877) (lf 13087719478) (lf 51131384569877) (lf 51131384569877)) (node (lf 1597507) (lf 9298276022413756923988) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 9002956940865608237068) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 990900775847329862) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1062964968028782672) (lf 1204359)) (node (lf 8117414155484147122316) (lf 878301994572759086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 1004418174752014344) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 7231889370199221420052) (lf 7852564549) (lf 7852564549))) (node (node (lf 6198790635083801870468) (lf 3162419) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 8855193839290336739344) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998051014) (lf 1004403883919212594) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175177963) (lf 7305712384087305895972) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 3228003) (lf 1204243) (lf 1204243)) (node (lf 133602945163411) (lf 9298113859841822457880) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704738771093) (lf 5460866824533992112136) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 8707854085975643488294) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84628054144109948558278664) (lf 878297595049787416) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16711622825) (lf 138550679928886) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675210) (lf 9002956938666584981512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250171) (lf 9002902924058358759484) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 4630683653) (lf 4630683653)) (node (lf 1826967) (lf 1135014320695902262) (lf 1826967) (lf 1826967)) (node (lf 13356277897) (lf 1099000914021089292) (lf 13356277897) (lf 13356277897)) (node (lf 1958119) (lf 8117396136133673811988) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 12416524455) (lf 7896134284241535614992) (lf 12416524455) (lf 12416524455)) (node (lf 118211795902611) (lf 1004421476508172344) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194343) (lf 846766895268331556) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 3277175) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416491669) (lf 116558702215196) (lf 12416491669) (lf 12416491669)) (node (lf 65426781003847) (lf 6789140484234552836104) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 846774591849726002) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822190145161576596) (lf 878297595318222876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846779546229620890) (lf 131955757547606) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12839492372788973043740) (lf 7969732107153134878732) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792886373586534460) (lf 7748524331441874059332) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4765048839) (lf 3490073) (lf 4765048839) (lf 4765048839)) (node (lf 303139) (lf 1080980471888609364) (lf 303139) (lf 303139)) (node (lf 14698537163) (lf 1004393987374891044) (lf 14698537163) (lf 14698537163)) (node (lf 2040037) (lf 9002893894868871446548) (lf 2040037) (lf 2040037))) (node (node (lf 3154255887) (lf 3162443) (lf 3154255887) (lf 3154255887)) (node (lf 1053944578863022218) (lf 7895909108658213191704) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995625029) (lf 1062972120760156228) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952557) (lf 9002902910864219226148) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537345173) (lf 3441023) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730989123407855638) (lf 113260972589096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 7231889363602151653384) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528440393785) (lf 9003001997752602951730) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698111123) (lf 927848736896958504) (lf 14698111123) (lf 14698111123)) (node (lf 16980091037) (lf 9150539936938691559502) (lf 16980091037) (lf 16980091037)) (node (lf 1585317652275527712) (lf 882782498147827724) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 9445872513899808129212) (lf 8117513256112264724548) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9739988966106397196292) (lf 3162407) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 83572547584016) (lf 1368103) (lf 1368103)) (node (lf 15906611341) (lf 1004400584578973734) (lf 15906611341) (lf 15906611341)) (node (lf 15906726091) (lf 8117540251321749930004) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 7583686673) (lf 136349643374616) (lf 7583686673) (lf 7583686673)) (node (lf 102762974726248130400632900) (lf 122609640030288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 9003074047650059616292) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893319) (lf 927820693310300176) (lf 10268893319) (lf 10268893319)) (node (lf 66524279021593) (lf 100067235512366) (lf 66524279021593) (lf 66524279021593)) (node (lf 136903762026649) (lf 7453331357280361742344) (lf 136903762026649) (lf 136903762026649)) (node (lf 17249018041) (lf 9002920936257845018680) (lf 17249018041) (lf 17249018041))) (node (node (lf 85837127663781805736280076) (lf 13826023502) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 680003) (lf 9150666042126304673878) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 6125057704176870785044) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 9002956972751445442630) (lf 2023647) (lf 2023647)))))))
set_option maxRecDepth 524288 in
private def p35938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ae4a288aaa34b096408d51a38e264686208919f91a224e2787c12122d1385e70b8f0ea33b096c1f9519b80e2193421c519981ee03cc016441187f210428cbc01b0bfa09f28cac74f232706041b84f0b89522ec270cce1909b613d42788e569c33386427484e51cb1386673c84fd1fb917263ca85c90fb9133e20384ce9c2f385c70c84fd1e15385e27484e51c2d46460779076a31f099c02391510bee09f28c6c2670c8a43a4009829ea31707340fe518989d23f7a47ec80f230212d4482890712b6254448788fd221e08942a35187901e159c2dc9171230b092c8c1c91b03fa219e4638866a303074c3c7917f896a16528bec259037545ee3cb83c0a2f31afc35e8614a2ef092c2dc9175901e443c3b291739226250e4a28942a2e3092c2dc85e0a2df1914335511580ca011404f46378c6e44528b6ce5f1fce13747f0516b9d0a3fa42739032a2d30fe401f8151222e1042267c6ff099d459e20384010a5910ce2eb87550866155a8b2c5d720a645443aa85569e1f386c78d84e71e1d133e09e84cea2c710143458614a2c31814011829ea2bf08bc11b81ba912b19cc05285f5059e248c4628894a2bb04cc268515b8036008c04f5159a29a45428abc04502da455600f809ea2a7175c2c1515180ca0a7a8a7c5d50bae132a8a6c64b0c8e200a187c265061d452e12981baa293101c09984cea28f1e5c1e15145902e0fc28a1c407099d20e64868838a2833f1c7e8848b1fb544fe1348645053544f612d83db07e144ee3cb83c4a273076410e51378d1602ec16f513584ae0fb2899c2f322631b2c3638614a25f14d42b7440d87f21032896c263014a0b42895d12b033a06646d4512b9baa065c6d751298212042c691512790121eea892c1830aa9448e01d8412a243098c05482d08827186c20941ad8c3619cc1fc8263014a00ec16881ad0825234648688d0a23f08bc11b81c2a23b048c01e84e92112446e841815090af243442b511986fe1c4a88bc8d310b3231442c511580a609f23d1c6010c061e8a829c64d20a5444e3fc87fb085a127a888c6250c8a1e4a887c5670bc144360778118a2170f74884c81707e5441e40884af0bc5441612e83f2a2070fe430d840ea203029485648f38c3223ca87fc61d0ce6098c05290a5059e43f68338872a1f71b6476550f98f26204c40150f7880617642eb8438a1eb06740cc8e328eff1dcc3bf8802913f02a4167411d9292227a08bc11d0466045a879c0f1022907160e286210c3a3faa0e2ced10c323b4a0e0c1c104620712878c13d09a50d7e1f1835ea1df00d420790ed80fe43ae41988caa1d318ac13e50e7806a103a872c40300d603ec21c431f805a416418f8370a1c718ac870c04b04f9437e2f181fb21bb244486dc95110c5436612d90d78306070a86ac56d20e91e4e3c987910c29434e12e90d181de046a13ec26704f90a76134829ca0a709a482950cf90360e441fa50cd8c4e1de433550cb8806097408d806b01e210e2864c1cf0b2d128e2ec80fb0945431e3cc84c10b45245e48c8916a18b097408d50c3809204bc01650c18302096c1c781c284431e7c35e8802843f087c1178220a15317d48548698a17f13f40908152a17b18f402f842aa17709d485cc081216f21d4419c94b106542be36186e0905b185c31586291d663dac12f804104ee21ec41688d10c523dac31583f91d66010485750b5820a031a859c92910ed42c647d895b10b542be30b840ea15b00bc08380c6a157208446450a9924a252448e50a78f6213ec38a50a584be00e413b50a38ce21a52850c1e902a5427e3398694a13b1ecc34b509b81b208141058242a133103c34c9097919a24a649e8928841f083c08880d8a12b0b9479350938f661c52445c1e902d906b60d6888a905320a449b8714a1231d640c6837091bf237c0d6c9491191069e0d681a70485423e30f803f09fa104a846c6df0dba200a845c4e90246054a844c62104ed421e3ac818d0aa94216125822d0bc221a44ad890ea10721e442ac92f10a9420646f8949107d41fe0bb873d03461dac83ec85f1232251a83dc6c10dc141e6119823105ee1ff41b950778d860bda83ac3e302ea1cfc1b090738ed641c6454895b128141be05880d8a0db1dc43be88028d37191415f836500da0a7a34bc69b0bd21a5a835c6710d3141a68348e4f068238c2834c3470672390a831c347065a38ba003c007000a41a2097c12f025a090a251c6cd09451f8e2ec86cd094d1f863f087ef0fc50026004800320c541a6373830e91131764251482f905e222246dc90d11b523564a488de9043208446a50679292222a412c82511c1419600380030ce60b3a479c7b30d3122e641788b891af20a447948a39052228a412c82511ad418e3388458a0c300cc0178dbaa0bf1a6446f8949124922064a58880a0bb10f46f2488d9102252c446487f929221fa450c8a1111f24f4447484b922a24cc425505b830e062c016505983120614016505782fe05f401650558c4a1b82829c071053d41462ea845f0945413e1e7904d84ae0fca825c8bb12b62532824c5690ace15745925047846208dc10e50458fea1fcc2018405094d410e1198239043909d612f8274a0831fbc81fc1d9078540f6034806d0485369e1fc84f308193486690903d005e00cc6d3503d9a4234bc01c8d1e9a4300c401b803d1a41) (ReplayFast.packedGroup 6 0x2f5a92ec38d07ea1fc43f9924c90cb2194460525b809241ba92cc04901b1495e1f088bb10560ebc0b7830b06e1495611c85a4a4a715f40e05251820a080a927c09d21b1493614682f7047a0dca8ddc0fb2375492e063884911a54926469840ea48f0044449524588e61b82030c061013d490e8d585e0a48308e408d41a5849615a40a481a522e148fe86d81fea47b06040df523b91fe244a91cc431094948de4838910a3ff47fc208523584660fca413c8fb121e17920b9c81d220905c60b98171061e228c41343b1839a0ec2919c1d503ae00b21d8c3cb0761442612e9108a463076c10e522f83b244ea8d7c5e5034b46bc0d2522d8fe21fdc3ef522b909224b2914c6a70fbd489e3a88802a44b1aec24b52238f360f0c37cc6f91005488612b921f903a0fca89cc257227148763f982f6a437245c2f252198f3e0f1290bc81f10e609da90ac2492422484e1e586b8a42316ec40585e2a41f205c8ce520d8ff20f12905c1cd07631e2c1d852098d020b6a8e5c0db0452472a903c5e5235e068a8d6c811235a441a902c2f105ee1b1c16f52038c464806020840b04ea47fe43e88d2a3fb08f40dd51fb81d212628fcc7a10b4d47de12d83a307e947d604d90d28d731e2c0e683e10b76202c125890f122222ec86d892f07620ebc0fe81ff0f7a1eec84c80a50ce61b9c0908695124a419c08e886f059e0c3c3a186b910e147ce16a82f286431e6c19051f181da046a190c1dd06420f1a8f7c86712ad47b604d8116a3d703c408d51e9882a113a8f3c1d30b2d4796119823d0379478e04c91a4a3c3019414e51df8d8203c483d811908ee22228eec4450235476e8d685e2a3b3191414e51d78d62125a8eac2390229474e3c48596a3a3187485291cfa1661a628e3c24b238d47360f287a10b49472e1d882cb05e9472607782f4a38f441c8e2d0dd03fd470e07791bca38320440ff90dd0bc546fe40f88c8a2ff073c3c4917ea37b1b0c17a51bb8d9a0bd28dcc7890b2946de4978920a36b08f40e151b38bc246b63de91ab925e24428d1c871121d45de415890e80c7095c1fa406180c2018c1215175802221a28b6c6250cd5459612d83f4a2b308b448f511d8d821292888c04301b2443e00e809ea1df187c8d150e78c4a45ba86fc42d0aad435640590bf8b761782853c6c305e5230e461891aa13702fc08b50998f7618643de48638496218a844c049213522561318894a0ff0fe484c507584d246b2831c269235523f639e88fc9b4f159c8ba496584d245624b1c24b21bd25861fc90ee92bf159483f495d8ace45da4adc26922c9256670c916c92a3203c887494f86fa41d24a5c619214d25261be90d4928b09a4888493f84be4472209c3f9082524f61fc90e6913f19e444f4933903a1b8248cc03d2111083e021820e921b00fc85f4909868a418a138c25f04e10b4613182d0859f098c167445d87fa1172212c3fb084910ae1fd842a86c30f8c1b0428b84c20a2a144c261051111661fe845884e7097c139427784be09da188c2650621103e1fc840e918f00fc6d3440b87f2102a25bc3ff096d109e1fd842688530fec214484d918e2132055c8c70155230e46388c2915f231c457422d923208b2432c91910c9231648c890890bf246442f489d918a227243ec8c510f9212646288489077231441d48a7918a229a008c90d0021211e486884691eb243447a4931926624c2473c93311cd23de4a288f691ff251447f412b92a204aa497c951129d241e4a88906917b254445e487192b621c2415c95b105524164ad890491f7256c47d48e592b6239245dc95b117522a64ad88a88e8f24bc3a34937925e24da45ac92f1169242e49e890a91db24f447648e3927a238a44dc93d1135210e49e88429207252c48148eb929623aa459c94b116522664a5889890df2524437481f9292207a477c94911dd1fb64b087ec924725943f6492192ba1fb248fc9630fd924764af87ec90e325643f64747927e1d1a2fac91f0be921be48e85f490db248c2fa4869924217d2116c86f04592136438822c907b21b4116482b90d208b2095c84d025502ae41e80aa802320ac0084827904e0042411c8230021207e40f8010875b0f841d643af87c20eba1d8c3e10761115e1fe845688b70ff422d44b987fe12e28c7c2b9231d463615d918ca2a309a48a851258bae44928b1c26b22c54576203915ca27b0e6489e510784a2441a890c6792241443612e910ca1e31bfc878508f87f2423a852c61d214942f61fd90bca18f175486344a78bb2129a16cc26b05b10b7613582dc85b709ac16d459f8baa167a235c40508d512862ec84a0893f176424f44a58bb21292265c40709950a7e134829e853709a414d42a184d20a8216fc26b05bd134e20384d2899b101c266429984d20a622acc5d70ab1155e2eb85568aab175c2aa432384da0c8a170c26b05c110e6201843889a3101c26845518bae15422a9c5d70aa5466e36090508b4f17542d345a38baa168a2d0c5d50b4116962ea85a4a32b100c8cd4395872a46528b0c63121c1453e203914ea26f09ac89b46138c264582885c2572215421e2eb90868d3709a434d48638bc224444a8886307c2073484281ff01b602fc08951b1834246be489885d928a21728d6c299053e191c17a51ab8c8a0a7a435c86b045946a60a991a7a22e1042480c9191201)) (q (ReplayFast.packedGroup 6 0x175456e4b198bae17548784ae195c216bc2dd8b2a95bb2c642d78adca7a3187c8b45395918e4e5446953cf82be174a9e6c5d70bb22c4c2548b2296a7175c2ea85ad0b762d4a0a6d1170299232e48188ca958b12ac56253cb80fe03145fcc84310692f8e2eb85d50bb22fe42548be2a5d34ba404353c985ca0a229e3c4d509b24f0c61c53c58266134a9e1c5d70baa4ef29e0c4d509fa139c61f8c39277f1bcc8a753bd826613329ddc85902a54ee661c8c2f21e3101c87853b78cfe120a3dfc80b0f7d4ed65a88b4f8b5a2d3a9d9c7a103ca0f1249cc61f126a24e408e88d1000e10429d8c67126d7186c9b546eb8dd61e2c18853af84b60e9c1fa53ad8b6e1c2c4a891730ecd2b8e1ea914695c32b8c570439387260dca8eac22f23a92b462b68ad0a757017c14453a98c8a4e6299cc0a70ce24ce29d3c48b15794dfe9bf88f591ea22929d2c7950b3d4e8e051822ca743041c066539f814e031a9cec1db0b4d4e6e053867108b1424e84981f31272215c845539986c60a7a9cbc7970fb54e5642c8150a237446c85253938e5e1f6a9c8c759256d417e053867120be11629c7c0390066349a9c2c12906224e1413b538d85120c14441c89b11054e2e15282749103220443a53898b3245729c3c3cb0e294e1608e8872a39f473c13a537f82524dfa9c1c623008209da9c0c62323ff01048ff537f8dda12e29bed33f123d4dee1ad8380a6f306640415377801e0c429bac6230082103a453c6730d3121b618888a710d946868d08714a6e717e49b8c6090e694dbe3138734905f20bc469536d8bde0c3a997c30f265e22929b2d36512561a629b5c411212e1a529b4c05905524baa9b3c04126294d96468908e80fb01640cb807ca12713a43729092a6c7139c208536184e642ce8598694a6bf066c0a8532387564c8a9aec841106602029adc83f11aa1162412c82508b14d663799142a6af048c0a8533b8f6e4cea9aac035082243ac04053539076020a9a8c1f702a54d3e0988322a69b41f40d04f0f89fa3c3a9a5c05b01054d2602d819701054d1e05280c6a68b19e422c521ba43622b29a1c62104e94d0685b808295a32b442b18a86a67f03a4116533d8c9a01c4150533b8c3a09dc859906aa67321cc43d887711aa211c4948459018e12b434a53378c4601049895335833a020a999c0a7265947fe8ff8276a66302a433c845aa65f23442085313a62609da996c87b108e032a995c879126e1c42994c6f30e694c9e09e86ff06454c961389319018d4c8e001800505a222841885321832e29fa98fc2c521c5446688c8150a63b0294065531b875644b6339912ca633210c43b5317911210e298ac275262721ec468840ea62302c416c530f80b610aa841c03d02a2420c13a530d813a070a985c6ed025212da984c2770e264c1e49b8878a60b1b9c3895303874205940df530180ca0a62968c56525a14bfe1f0878b10e14bf6135826905e51bf640e91f68df31bf437c52fb8f161ef297cc03d04e14bde1198888a5eb1a3c370522581d24892979c183037949fe12880e124fe1792978c0d504aa0872977c25b07d94bb601982b50c424bae04192e9a16e09d2973c059006a020c972d0eb08194b8e0f287a10b4549ce4059272a5c303ac076802ca5bf07341d7c78b075d4b7640585ad0bc54b6e20a852ea5b31d140bd8360a5af0974905c3a524154b5617b92050fe6413a961c3cb17494a9e12e80ef25864a9c86952d38b7607fa968c1770e7a151a967c30b0e060d52966c4a915e92dee2dd8b7aa597188c20852c98736482e40d83f490cb07341e5886524151fae4898915128624c43b587eb0db54b16457891aa5870974077910d01624b14176826b25860e1414a83f507da1fc41e682df0c16034c963d059005a0c541b852c585ee1fcc1f983cd24094b0e8fa910d016209ac077825d25860fcc3f787f305ee184c869804300ca4544016860105be077418c83c2a58747d488680b101de0f3490282df0c02454486950c3816209ac86152c18496073c2d791c5a38a1782956c37d25594afe5cd92bd86fa05d439f83609b5f07dc0fc8daea5774ae45e285af16914ae62d685bb16854ade0c68558a40f093c9034ae38b5a2b8a95ac78923b54ace12781a2a5631cf43b352af82ea05dc5cb52ad82ea4aa209dc13b026e090a955d19303020cbc0df52a9901e093c2b69206a54f0bd417887f30d960fd41cb838522a14a961ed9108a5470e640dd52a183b20f4c10c529f83b2090a91cc0f90d8248e25f4c1db08ca16925efcbdf09562b2a569cbe909562b4a5f5d29f15ae12ac5f5529f895e12a4560529d8d9a03ec2525297a52e2f1a94dc0d702ce087a934c17b24d14a660589292a52f12bc55952958136046a949c68105b948be1eb922ea3cf1e3c8f3529183b2451a432c86503fd4a3e0bd8745045a22b41af429581ee0a5417b528d80860362945c4bb0aa94a262b1817722ee1792943c059051549ae366926aa50b1a2416f528390be22b2940c86503f949fe24b927d91ce245293ac5b7049e49d293dc18d0aad49e60c18556a4ef0c045b452758ad249ce2f091ab0f7549c64578922a3b7202c8ed526fa3320bda936c407080a1682935c0fb05ed49a63a2835ea4cf128c89b91baa4cb243c2f1526388ce078c2d252618ae6155a92fc5a5047222225ebc78b0f12) (q (ReplayFast.packedGroup 6 0xdf457254e5847a044aa71c0f10d9d538612e83f4a9bf016c96154dd8f1e468aa6dcab329b30bfc5c654d7971e0bfc55a51eb8bf217dc86991eb0d9d52d601280d885db1fcc17694b507dd53569f785e4a9a706341468372a9a30a341c954b58c4e52d2a67c847273d53361808a8aa9970c0453f856315595326572856316c552d63fc87f30fb618aca5a86632991468639f876a819b244c064c73f2341000e0668003019153263f994c917922d9c3d983f304b6097457e8ab100f635441cd844d178e15b477d54c98fe61b64a6487b31de152d631594b4a58700d496154b58cc652d2a64d105126152d63f994b516ce0fcc12e8ab105f62e2c3668ebf298f12ac5d754b58db23afa961c0811d3343ac49e493196d60c0455a42ed8c4e0bb43f983ee85db198c176491581de0bc23d7c25d20dd0bb63fc87f30fb618ac77f82ed16ce0fcc12d825d15fa2ac403d8d4f073611345e3856d1df10bb6a6387f30d5a0bb474883f304b609743d78301055a29fc6a7844d1df2197c2b68ab28f5f2dac54c87af0f6a441c25786db922a24c436d42ed8ff21fcc1768e9907e608bc1e292c32969531e3158ec4a96b52d45ae83ab1d49095612a8218a98b00fc27e86e721dd530e89b8484a96f1fe43f994b6a98308bc1f954bf8dce0484188482f905e103a176c5f90bee0bb2a5ec12128d152ee4a0876685db0bb414e801d05b94b0e1f9904d25860c0412e94b995162a9c1e58ab4a96f0fcc11783c2a7271fe43f99392a5872d149618bc8a96b17ec2fb83632732007c191542d87fe50b29b0c61d26c14e163769384a23700e488d51af849e46ba944c24f25110c7e307831ea30316ac8c05363807e4d8a03ec2af00f952ce01d840ea75b201c9d650938c32424a9d0c02f27414ad62d692b4a4ff12ac93f52d384964b4a93ac80b24e94aae1c492aa91fb158447e54b1a94a25caa57c4f1293d26ae12589aa904f158441354ad807209d2981c03d04e9246612f89188aff15fc981533f87ca4cfa951c25b254545fe2d9917ea957203c4a454a9903a0fd2a43c189290d4ade3ac92b6a8e71354a39439383020e4a9c7c041271d4b7e1e592de97d3171c5f4521184964842891c3f92245227e131889ea91f011ca47513d902e44f2a53c22f04720462a52c2fb13a9528e31184f923fd52860528673059d527e30f8410a93b481416c549b88c603d4250527b8eb249eaa4cc63f0c82200a9bdc2a726f5525e2dd91aca75b159c9d654958e7e0d7aa49c0b1015a0bd2a48c5e324fa1262a47c2c721d152360ed85a2a9171ff43fc870122f152263fe85d70316155c035c06b0485521e1498372a907520ca42c10b021234aaa41cd97020a37b2a40c38b073e0a6aa3fc329064a086a95bd2b7031a141c2ab49ab8b5e17824d4c9a913561852a35c56128d551f63628614a8f7038425686b1093151e637a8734a8ef02c416f53af90364ebaa3ac25707e151ce26e84f509e633849df8cd8a8e330a426e84f5187250a461f51818aba460491b85dea8df092c0fe546d849607faa35c80f2561327667e93db193951a6373830e904f203c127882725a1519e3368671287233daa32c8ef096d518e29a930aa8c3084492d545f8246048465547e98b2a1fa44154b738ac22dcaa2ec6f309a52dde17a829c96db2db42548b76a8b723ec4a0545990de19b4a1c5457901e4b02a2acc7703ee319aa29cbdd09562b2287ec25f123243f444f477b8bae1dec0dc8582a8a313bc2718d08a89f08642e9534980624d2287bc5d70baa43daa08c5d70bb25042a04c5d70bb25022a26c21124b12f7e2ec93fb163a02645ef544b808e09f29afc12309ba4d7aa24c4150a59511e16f82f4a88b0e2c2c1544382164d5260cc03d02a130362eb85d9183246546064c818bae176465b9195190151062ea8b650b5e2cc2a1fc87f106150f605882dca8771dec0da851f22a550e62ea85d9286f02cc235543598a643c46225433848208d408d5431904242f2a17c1b327cd50b609486ed10d950ae0849346a85314349df542790ce248aa12c2e52719508e0948310a7f3122c9fc542186963472a0fc1e9283b1e942e9541b891614d458953d7842a175429293d6a8330f8c39f8870a82f1a0416f541586b63212a09c50f2785504662f919518d5503e0da93e6a81b11e462d540b90b6068aa04cc85232a333aa03c5d70bb232348ca8ce8a80b175c2ec8c93232a33c29e2c5d70baa4f12647cc8f232a33aaa01c34b18ed492601d80cb10924922a00c6810d554eee20693bb11a54ffe3b2894312394ff62f8845aa7f715b42eb856317dd4fe602f863d08514fde2b68be6a29f17542ec848b0b0e2d2a87bc4cd229e007c30190f6a7eb093c9f9c80f27e317849f7d1730ed54fb637290eea7d714249e153e98dce1c529f3c51b22a523c60bb824f0ac6202c8d885e091c70dfc4af48d78ce223c446b88e3119e116c0018412a7cb232420553e3906220d441089290852179c34c53e18686070a9efc829119d2fc62548bf0a7bb4f540a845138a264f0a5a8c5d516a216bc5fa507f8c3641fa9edc5d50bb24f6605d868b08d54f5e3ea85d2a7ab2154467840c8a830cf40df453f8a8214fc9e9c4950926456258dc01d01b12a0e083848b1505039e2ec8b1109522c6a072c0e501ce207a8d0c9430ed52cae27291a095bb) (ReplayFast.packedGroup 6 0x54d653f82fb15dd54ce5b48ab305f62e32a98ca8b05f62cdaa97cab505f62e3aa96c39922c954ae0bd8546aa5301ec95651ad9416531c8d64b658b5e2d928c2d1850bc5549e2579524a98f531c558552589522aa2a91d0dd0bc151b686e946caa43158c5be551f879a0c8c1a9527da4fa51ea443c8871e2d49c61f1874524e24b628e3c4a9049e471aa8ec31315c5546e0ba9494904720cc41155198b4a167c0ef9142aa2f203c90d54278e7a152290dc24f24354eae40885e4a6c320442ee531982820c2c1aa521ba57a15b490d40118c4a0042974c041082147ae39f837d0ed5471e40886db0bc944362b4856d177543f601992e8a0e715b440781a320fa1d9a832c18d06e53c7e0208274925b19c49b040118cc60042425c6730d2a2494496906710fa419413a410d9096043278bc63d27553c4e83992d88397057c92c40118022072c12e910c9e0315b4a7c493180724d1c176d31904e9088e01980592175072e3f9801129c20bb40e582a51262088c952801087674ebc5a342238bee0bb400881cb05fa03543f9825d07e60f2415285f904461b3ca1e8b37171e03c42dd91eb23c20ecc36c8f1f088a11d425043b3849616ec05f95151e2e3c0423a86271e2643f478c4223a54e00420e5c0110fe6072ca70420387660d4a100c2010446080a0e5c011017e035459887f304ba0fcc1e48b670d5a4a941cd8385079a2dac5b48b5b16ba202439f83e3039a1e2ca1392d280230bb40e594970d9a097c3f98ab1175e00441f783f504ae12ac8d6cb450792283c1e683db174a2f2487fc6b9242100460e58011054a24c61cc839b070a2bf45e394ab1735072e00894970d9a0b8c3f983011552072ca6691ad07de0fd412284a907920f341ed8aa7126207343c585bb2422476c48789111176436c1d890ff25a546b618082a507320e6c1c294ed24ee52ac55240118c4e004230bc22703f9072e3f981c987b24132008d4970d9a1fcc00883ef07ea095c1e4949705c60f341ed8b67299a2a642568b5d126216ec90881cd0f16243c8e391ad117643fc1d840118c2e00440e481caa2b3143c2aa41cb87320e6c1c283cd07b62d9ca4b86cd0d5a533454c8b5f12622d745728b6916b60924070880907c207343c591588393185c1ec8011a92e1b343fc87f307e641343ed825b16ce2cc41cd838504be2a645af89d7095a2b94498827316d22d6c07088110b7621ec2b683e302ea4ab4842807900ee07240e58010aa2b16ec90890dd040512b654c84ad16bd544e27e9380a99b53345985497a92e2d9c55882fb17152ffe8ca90e505e12cb6596856317fd2a7654f84a9153954461e69476aa1f01b414f54e3856e0aac69e510d8bf217dc88694e3023108260578208a18b03c4862550d824245d2a85c1e5078d5426038829ca98b01b4a6255079a960ab4746550580b24b0aa81c4b325b553fe39f93aca9df08e4a7782f0a9d320c40404dff839e461a36bc56d28ad0bb631586d705da198c6ff51af879a0f6c5d28bc90b761ae42f04dff9bfe01d43f98b6729c22ac432f8bc729d246ba6ffc6630fe62d9c1fa94e104b62ac457e807b1a7e53a432f8bc685db53fc03a86d705da1ff41cd8bc7088a11346ff8399178e203c1bb86ad0ffa2bf4127895f177e49ec2ab8b9b02de0f341ed873f25662e945e492ff10b537fe2b6856115fa37fc5df51598e7e05d48ac54ff8dae0bb433194feaa0304146a454ff96ce0f9c1e683db07b20e6c1c28399174a2f245a28bc717362bf41f088070f16091c0e6873f02ea53fc8f58ab0a9ff1ab417d8b8b12461b3442680e1175d53f6407824f0ada179258dc013163553ee2b08af8a9f32bfc2b18bc0a9ef2d84a7ac3011555082610480d8a92f525c17e8301154553ce57782fd15c922364468288910f221c46d90bc91070a24181c883060553161b2829ea92f2a6417f8b58a65f00d483f4dff8356155a36bc62b05da0f243f986d7079a0f6c1ec83f529c2091412d86631bfd43ee53f8ea585fe2bba708cb7f05fe2a926ffc7fd126253b46ff8627089a197c93b8ea50db238447574ea59d6e3bfc3b18ef89bff53b46ff86d91d5e1b643fe8e110cbe49da708d4eb06fe2d745988a990f16073490885bb238e243c08192569bff3adc6a782b716ba2cc454c878b292d22be2b290bc8daf18ac1768377067a0cec192839707b60f641cd838507321b5c57282fd06022bbc9538a7e8daf1fe440087f30d5a18a436b8965088a113445786d921f63bc47048ea11dd600fc27e86e70ada43ba457c6171da23bfc7088e911dba531477c803f09fa104431e805f0aca2324410842a8daf18a430b85f71d4a1b6499782fd060253cc6a482fd060253d439f83e30dae0ab495e894f115e06647098dff12460a6c3d392a7126153d65bf92a7154953ce5c692a715654cbe36b86d916d22cc45ad873f1c124ab4123819929a93a967688eff1c223a946a7932f007e13f4373819921de20344a782ad00b2510c77754f18062350a997ced11dfe3844752803f09fa1b9c090932ea98b3b4477f8e11298a3a92a77c3b9016e4812a76ca7f06022b92a75c37d06fe2d6a95fd1b10bc949de93b8ab2a55309fc14692bea35f1fcc17d8b8b0d9a0fd45d7825b04ae203c2558afd168a15b48d792a9029220b40bb8bb90ae22efaa74c37f22ca2bf2a73cb5b16d2)))) (q (q (ReplayFast.packedGroup 6 0x4ac6364947ca5530bfc5c0525d820a2a9a8facb37175f0bfc5454499892e1b44a4b86690931239e36486c52ac11db61c683f50462559a24cc4970fe61b44a4b91f721f6093c24c94db0eda160c473849709321fcc368949723ee43eca6d856b0ffa0e341fa83ef0462095c1e4837107b60f34198832f29ae1c2c93a8e830f16052459d476d892e536c24c87f30da2525c127876d11cf38441be873f275a55c4a6b476d892e536c24c87f30da2525c3fe818d071a0dc41f783c907b60c4ca6b870b24ea1e2c2c8cb81095b0bfc5534499970a0bfc5554497895a47d43618591002212b43f9849709324aa22b9c5730ed9126633486c30d9a531c558824d141a284489887fd178e203c2b69547122612645df88e717360df493444998d9a1b0c5d794c715620384356824d178e551c48788e50932107c5068a1122621ff4a92521b86360f0a443c8070e161d9a24bc011095a164433486c31772283450891310fe6125c95486cd0d862ebca638ab101c21ab45e3856704a2203c2f2890f11ca126448989430ffa221c5df94ed06fa239c5cd4887978e203ca6382a305c614cc92e8b9b110e486a24bc6cd0d862ebca638ab101c21ab45dc8bc70ace094440785e5121e239424c89131156283450891310fe61ff424b92a9a3ee2bf224bc41f178e0a8c171818f2552160c2998887257a2e6c0c68497272149f63f986ad209e442c57992ff1601239e1c388e6a4d3250c934870325614976146818d210e125e37f837484531fe43568229038e073c24b8afb08a2131c2d348e7851a239a892c7f90ffa12f43918700a0f3101c2018a07272227da474c04902d9239e18b836e9107101c20185508d9709b420386ff0c29164625686690d961b3425688e70fda1fcc8fb82a305c61ab440888e917822bfc5d894f9173a05dc12783e30e8a1794489890f11fe22ac43885470a9212cc21184210b222acc44194e106ee4b622c8c7f90d5a038493f882b08a216440e385a7178523a695388110d961b3425688e70fda1fcc8fb88e9172f1fe43568af515e229fc57c83e302f61cfc12880e10ac2179493f8913121e114447f88711056151c2c881c70966169c57d48e990221b2c36684ad11ce1fb43f991f71e02093c2f28913128623a41f783f5045e47ac12785e5122e1fe43568b93172e2a94413873d24fe12cc22885a71732163448f83e1079a2e42474c39709591fb61c6925d051a41e2365c4ad0cd21fb43fe84ad29a61b3447387f323ee00443658aff173a204447484bd0ae215541188dff872e0fd2474c175049e2eec88688e906ee0fbc1fa83c904ae0f345a38149230523a65dd955f03922d1a3f6c6cd095a239c3ae87ec91cf12a425791f515511fb66ff8011095a1b2c3fe94d30d9a47d440687f323ee1ab43fe9125097a15c42aa816f046e49f457a8af114fe0f8c39f825101c251eca4888e911ce16a442687ed218e162c57d527d8ada55ca892c80d2ad255cc57a8af714fe49f48925573901a093c2f28913121e250c47291eb154a51ec5c95571872e55be1ed83ee9bff14cc17184ad0546221c20f80110d961ff4a92841f095a1fcc8fb8dff2ad3159c8868af69bff20343fe84ad29a61fcc8fb839707de0fd41e482450462095c2f28559121e12cc26389051bfe2bdc56d8afb0b72073c2ca878907b62c026ffd21b172a2ce45cc81491bfd1b2e3fe94d30a661fcc8fb82a30d8e1b2c36682e313fa2044ab5956d095255a412788872a8e243c472947b23ea5582ab6c999133a1852ab5ca15143218524fec9fd13fe1852ab4d569226227cc90d8998aad3267490d89f6a9a70e34a695567862e0dc2934c74502f61fe43fe88ff115649a2ab2d0e1022d557e2b4824f029246c48b854ed8ad205dc41392b109d24afa48ac26b04d22452256d2a709594d8682d8556a4d3151c93484b306161c02892d3ab26c245c412785b715b6442c58044ad895a1f963f9952c8edb12f489247698eda1f943b451ad879a2d72256d55f0fe61ff425691ad0af61c6c928c39b0f0546b636186cb002219aa256c6c329da1b34256955f0d9600443f994f70cd64944ab2839b23595596a7694f70fe61ff4ab2839b0e3a1e0aab2c24f0ad24eac489885d060220443c0857507ea2ab412b8177299a05240cf82b7257d49462b4824f0d9a1b0c25687f316ce2d7c54c93ab1226243c488885d11ca436ca3d841f2aca2d8c0bb839b07de0fd41e48257166205242dc9251033d55963fe85750aae558e11892c8aabf1b0c36386cb0022557cab08301141a2844898556192ee25cc30a555f93aa276489855258ae212f42a851ad87de0fd412b91ac895b531c25683012a4953b6a768afca4ef49dc5e3555d87b61cc43ee54f7a9ee2ee2aadc5c50b4949860c192609c2f0a0470b5531aa622cc2a97caab05f62d82a36d52f16d5177ea3685deaab302d416e50b1a1624aca8f7d1ef03f9490e92192faaaaf1e2c48e55559016481aaa9c24712bd49c6140878b24e155461c28b5aaa9f15c4296554d896a4082aa5c24f275a1c2c3f39274a69b4d343b35549aa8e2f2c9088b46aa8f15b440785e4a3072eec5d385b9039a460c2ef40fd804a007c07e554586ee0fbaaa1d1b10bbd55060c68374aa7f0a044a740118cba0042a9ec0c9039a20f2a9dc3d9244154e612388070b7615b4a9bd2430f7d) (ReplayFast.packedGroup 6 0xdf435c50718b06113a6ffc73d27dd2ece1198dfe892f53345a240cd892e19940664ba99aae25761598e8a892f125c4ae80cc892f033424b8669292d2e5e04e9252972705940de4b87a0e246824fec157037527d613482670591131e263870093e3094425585e48fcb0acc6ac40cd8fca03324cdc17512cf1cfc9a6471f84621552260c40708064e4450342e9a1c209f4023811683130dc41b78189053908a60f082dc819b08a495280cd15fe203c008899d05d22bf44cc9179092e2bbc3f9822904ba0fcca7083770d5a2c044b38af10e7e13041cb871f064a44945728af324e22be2260caff101e443457b93ad110e092c4a0927d15b5033611480cd09824a945e544c1819a259c5ce8175002228641748bc7142a45e424b8b8d0fe608a412e83f329c20ddc356880b09822eec1cb871f064a44945b48ba724e22f02260c80b2abe54ec5a340cd8fe608a412e83f3079253841bb82e9092e0044356824f101e15b44b3899b0d8254ec952871f067a0cec19289f5019a2e7c5a48b8f17662ea41f1817501d254f2066c56d101e093c24b801113e203342f085a90b764ae44de89bb22f2130496d49f18d822ce45bf8b93172227c42dd83e501d2073489292af210927d64078b8713ea51f45a449f58e7e0f8c2b6880f2a960324aab8ba093e327dc4f99178933715b4407824f06ee2e6c95283d917922d142dd89978192244c2f049678fe6126411446bf847a046235cc24f2a8e45cc94046178cce2ac2114c2e9092e00443f982292a662f1c50b8a1315662bfc3608251176212ac1cb83f507de095c1e48b470e3e0f6c5d38bcb0d725522114c61705d2125c00887f30ffa203c11483f507de0914118825707921afc57e8a7f133226744cb899b15b61b048bc871f07b62bd45cb8af3160212ac35c85e48d7f08a43f983ef07920fd412b8245101e0ba424b80110ffa15b435f8ab115462a2c36083e50e3e0f6c5548aa7156a03a40e6878b0b761784842890f02ea495c55246bf8ada08a43f983ef07920fd412b8231048a203c1748497002243fc360918306fa1afc59c89f113ea2e4c38f83db09562e44a368b9e8d7f203c2b690ff0d7e1b0435e83c90ffa1db41b89187079a0c5c4fe917909560fdc4b389bd13f651b635c9546a3070ba440787f307de0fd412282570ada43fc360823100221ff48c189bd13762cf48bc84ab2a8e244c4a192812ace2ce28c1c2e9101e1fcc1f783f5048a095c2b690ff0d8208c424b80112306461c1e683db17522e3c5d98b9f07c2073406f84ab02ea45dcaa351878ffa1db41b883db062e28748bc518385d2203c3f983ef07ea091412b856d21fe0f241188497002216ec2f08913121e250c45d91830e3e4a044fa9186a50315b48d7c80f2341461e5c889f10d71460e3fe876d06e20c2c96f83cd13f60c5c8bc50ff8792282c50791af16892e5e2ad856115f2247625e855484531fcc0e48617092e08a41cb95310ada093c1bb880f092e0044a4b86c1070a1c7c48e8aa3154a2a9c554918307ca05d40e680e9107924760088497292e1c7c17487f90fe624745cb90ff22f251b439183db0d4e1f6a38fc7f3079a530438f518381922a9287fc56d101e093c2dd85e11226460c5ae83cb21fd460e17d80c916fd43fe4e98b5d13ae1ae25cbc9ef05f6276248ed4a513d51c7e35e87f907860f14136831b05ba009c8bc4229901e0ba424b80110ff21fcc57e8a7f15de26644ce8adb25021b0412880df22f20e3457a84ab172e12f4114890f2422178c58085a90e3d08a61f286ad0ffa23948fd8229083e20ac0b785588e3f1c7c35387d88c2f1fcc0e4910d05d21fcca3d83f507de09141e48617178e2acc57f8bbb168e1b040a48bb109560f348c146178fe651ec1f783c9221a0ba44078617132e266c57b8adb22e20f341ed8af30d722c0230bc7f307de0f2430b8b3f07b60f345a48b3b0e16247230bc80f0fe60fbc1e483f50462091417487fd21fe16e40a49171230e185c4898911044e07341be885d21b6067c1008105154a2a9c1898370a1ff0f245dc8aab1402280c36083cd07b62eac5d08bbd095643faa3dc39728f54436ab4910d15fd51f65cf8bbd02ea557aa3dc377092e54cca98880f2ad2092c940947b0b7245c40a481a52abe2444113817521b607ec0828385154951eea978b84a50354d45725253873a05949295275847a046a934c4150a6125763f9926885d325743f982e924d30e6ca7051f58982117c2cf4e11849e4eb25c3cb952a962e7a4aec7f305d253843688011072e18fa4a7c67b0d5524763c5927491cf173410f476d84d209b41b74617848e1784489891110ba436c30b81a08d9f1cf44ae463f8c7e19aa2c8d2df07960734940458b871a538224cc38529c10ba63688497292e19a424c84970fe61b44a4b91f721f61ab4a6d880d0b22093c2b686cf11ce1cf40bb876d1c220f8c1be947b24d224742578913129e468455185e1128e0ba42d4822d038e162c8638aae8edb125c3f986d1292e16443fe876c8d9f125c2c886030da2182436784990ffa10b4a9248e7970e0bfc5564591892e536c40687f30da2525c8fb90fb00221ff4127856d11ce179448788bb28f638441c683f507de08c412b837123ea0c2c1ed83cd29ae4b7c2c8547b849e15b440685e512264b664a191ea91cf12a425788e71551)) (q (ReplayFast.packedGroup 6 0x117c92f56578de21bcca4641e583ca1e841e143a7874e096c1f856558e9a15d486f565386ee0fc2b28c5ff0c221cd2b27c0cd094958be202862d2c5d59363f9849eac97077c016564990361e0ab23c8132c8b0e843c1564388ca17143508480a8db1194a36449d847212742d356418aa6154411e87fd094958fe24f84a10ffa58f611e8558a4ab127c25087f924a94ce699c90a4a3f307948fc563b8b8a167a3ccc7990f3a1852b1cc6c1111158de31084e10f6a56b2b1ac0f10949126e3fe849b0ab100a600c802902d951ee00a947aac6719043a88614ac63012c06c562f8cfe1852470c8eb11c158b600f816cac57084c92c562991a621f49c153898a1e4e22b13c0b30059589615b8000ac4702b40598888ac4304cc016561f857643a2b0ec6ed061d586e40b83eea717188c9c55619805e0202b0bc2c5038115e62bc8084a4774eac91d8548ac2b20442f156138e9e200a471c24d00f6238ab08c65b0c9e185281ed03d0541583e3aa855687770eec94253098c424c22b06c2f305ea03dc14f46fb803a03cc14f90768def1bec37b8802ac171d4440186fb0ab123b647688ccac131bc43778802a3eb1e648fa56078dce04a4a3488f5096d32fe3c485b10f711d2e65f82428e931d2c3a48614ac0b206c1cd8062ac071cf42b2876aac031d3421690df047a1292840d39f21024e6aa13c1770aca509aaffc81b29c1242e408890aabfb10b494e490b84a212bc2f240878d2e48ac00140858e9a155a000c087000202122dfc90b0b7d57ee33f846aabf34bf4016919900ca0bdaa2ec53128ba14aaafbc18103754dc631693710d5557d620284010c1617f43558480abe71bcc26555f18d6621c2af7c5f70c021aaaaf6c67d0d5557ae1cd83eeabd3194432e879282ab188c27381232105053e0aa8005029d579e31286010cfa1dfc33555e5856653e2af1c12302423d1aad7c237047a02f203ec03100f9565630d94b2a12700dc84948fd8b5623f2ac7c2132b5d55c63479594aa4b1e5cac7491d8ea22472a8dc8172ae154261be951aa9f71d44a9251fb8d7647eaa57c035295d53e630e94aca07f1e6c81f45738ea215ca832c75920c91936326950897d31e745f4529187ae4a42436c26510d905c60ba81709e0353e478094faaaa72034aa955e1901e1782aefd0970815249e4758926abbb011cae655db95ee158c5da55d9972a0a045c24af98aba15a457c55d794ce29b425a8a5eabab06ac12155d3885a49eaae8c9591c3213cc26c8e7caaeb421c18b9574a60f44dc2414717a60e1c5a485c90b119950c6a1888c8ab8f571c5b355cf807e010470455cd8c6209f2ae5cae50ada2da2a90c3db02e5191e323829a95d35484576856115d154862b695208db7204436d85e2ab9318ac31f55c789522d7aaa1c24f2a854d160549344ab8b13742779032ab8713d427684db1cf557061d58b3aab7f09741ed9144a2eb017c8ba4bab977212a45d550b7a16e09c2adec1230c3e13948b455bb856642e271dce331c86139471d55b98246139c8b455b786ae2fbc1a755b589ca43baad9c01f053d3e2e01a90ee9ed33da427e84e71f153da67b884e91ed1088e1548222ab63003403f55af8092143c59655ad8dca1c52ad5c8df08b1568e15495a2ab530d0c0de45df8496177a9c9cd751d660aa478351798ff21fcc3ed93930e4245e2ad3d5a72b4b56a4ad28d48ab530abc15a8e8aab4f3c1475782a91ae156961538d56ab470164ad0c61d2175383670681971d65567e72c81971ed5567601f84fd21dd566e37f9574a64b02949925599807a34d2acbc61d04e9565630d81c4ab27016c02c8f10ab23099c13c802cab1f0f541e2499b86fa266aac6ce7b09ca396aa37c1cf0b5e51baa69c7310a512fbe098816c963b2fbc2b18b1ca2f715b42b394d2845345ec1149146ab17100c200844eab131e2c0e691efa3de1ef2ac3c1330e01230e90888c30761561611b823d017a415aac1c09d0591560638585670b6e49caabfcdd3020a35c2145c05f0515239e0b488e6a17f201c2b690bea097412c1d8557d84620fcaabdc92f0f71043608685e2aaf315c484354d5901e1cf42b094d4aaef0b9470e5575827a13428a5c15f229555ce2e98480aadf21c43d38764a94b0c4ca5283c2aad30c6c1a653678c464d9aab3c80b292110de21b8072aac31704269852c979b158c5e64ad1831e2b42aabc1330a51552e1fa823106e5551e6cb95471f05508e3739422a48716ec9215073849e41ca596c13302d92c8e596856d0ac22c8aaa4c0f1094137fe6ff85e0a17700cc85d50b9806642e413854df8c36537aa43d487258d551e0cb8e70a9cb08c4a72402180420074009829320b201ca18fd487063d4d864419360a4eb08c493a553d80824ec2a99c61d21f954561259514aa63186c961552f815e02b41215523809a0362a76c68505b9537605b8242a4f315dc93c49fda0ae27f401650d78aee435aa6bc56102f6494aa69c561162d529611b8370a8fb005416e547b804a05b2920c22f248145ce1be9172a8db17042cf46bf84621afa825d04b25f54a061c2956ea4fb53744d55271872e0fba929c5af039e42128dbc40725c629c28c3c5bb2a464b4a8c1c39729c145ce40382470ad60524385899aa24b1e248db43ad849607349d588c3075943fe025906ea07f0f4c18d903e8d73) (q (ReplayFast.packedGroup 6 0x14bab72c0bf09095b8e01384010036101406c8482adc3100c20381830aee154ab6fc3cb25f558ee20284070f2a58ea366c6cd0806101407d84a6adbb08dc118821aadb740bc7f184e520715b662008407205e3f8c2738e7eadaf1b0424f56d583b649b2b63c403080a037c07096c6ada72b8c3cb83370fb95b2e40b82572d955b3e2b685632d9e29843a68a5aada3100c203817502ee5b22b67c55b0ac6220c52d47e381f61f8ab66d04120995b2ea3f8062ad9328d49c88a5aad8f293c3f18a24ad8b0e441f756c387221d3c1b88231219d5b060ea815b04355afe12b83d904354b1612790bf258a5422b5ed05324d5080e1018356a53f094c94f56bb84b620741c783f4ad731b6446147cd8b9614ba3e2c7cd0f8a200ab5bc62d2d495ad612e90ce91db23b425856b38dee1342738cfd5204e13f473856b1849616bc8c256af8b76092c8ed40b9817211aab4fd69f090d5ab631686aaad5719ec33e8802ad5315b40ba837d25655a3eb4783f2ad4f08c411e921d07e54aae1c492ab04b61fc41fa56a5a262185434082f495cf159c57356a38fde1c02b50c5990ba52b9e573856d16f1412e40585bb20955a7e2cc846a87d30eec1f4880296e312ac5b852ad89564ab2b4ec2330fe60bd2392c6f309a111a607a84688e331c643928614ad37524c94656998ada2bf2b4bc4bf0a592df62b3855d16f95a560c38554a72f205c9cb56939cbe13b472d503ba0763a042788e86a07713cc27e903aa497448c01d924a859f0b9416740118022253ab48c03b28550b6e34082da9e1f187c787568f84660bdab46d47906995a2e1ec9134a12b42547835561aac214c238fc7f10e3d4dde01f812109e6066c9ca42d187564ddc16842dba82e0b6c05a82f688d311a44445689a92657e2b43c67f0d555a161589202ad070ac49b3568182120b3e01d80a5018e20fc424906711a60b3c2f4840ea5570e1412d92ab25dd42c62b0837f02ee42c4a13567f81de0bdab3ec24b0b5e178ab3dc68128ed469e0c0950e829f469c0a755418eb25502b3cc5992b3559de2169634aceb096cafb5673833a4d2a99ac0592669316662c9194a66b0abc99a56718c6a09f2b37c2e3294159b614f913f00d20bd2095c12b10d559ae3729308accf0e8c9775615839a0f2c0ff43a790360e9a91bc24b0b5e585491b85949097187415282e50db2212ab23c3ab05ca2e0298dd31b20ce21cc85252d385ca5282143c11d04c21b9c090886f103e0a1ca3452278bae489a3a1c3cd24e11d0645d85bb0f1607341d883cb25fe4bec84c92d30e821d0c44a41df83be130c2d043b5876a0c8ab10c62104ed58760229620abd70f8c0ba884ca9bb1c2434987b88b2f178c91b8596a9af206caf554cf901e535aa01c81d07dd486e3cd921aa7d757bc8b651df84ba477a99cc81d29c14b961c283eca1db0f347b4c39707d938ee38187dc9a370b6405a94dc9937187464d4d199ed238ea689c4b525a1342e094961c8cc3195c33086149a07120cafd848699f359441a74cdd91061554121813325c1326e01c9338991f18042fc866a98ef18142fe866a8c0f181c2ff866a98b3421c8294c3da4f619348324c23862a0db25f2c09d03812f76a67887a975b1c9cb234acf9a062eb461e8109159e337401d8bdd11a6212464d4bdd959e33745d68c3d0076342c2064bad959e33745ee8d131a062eb463b844d1846323c01a810b17ca34648b082a31a164b940404be59a062eb463b8acf19ba2f74689844d1846042c647862b2a620a8c8704bdd975a31dc5ee948f18452f765678cdd1a06323c5ee8c5902162f925eecacf19ba2f7430f8d1b175a500a5f2c035118e06648764bdd959e33746478bdd1a32340c5d68c77127a234c41d8be5187a041cb0c89610546066462c8ceb809e43a25f2cc8f159e33746818bad18ee45841518d0b28852f765678cdd175a31dc681861b17ba30f402590e9291e0a8c6118d0b191e510a5eecacf0d1e02fc2434acf9a06200412087f50bae08d45ee847108de30f468c84471a26046437081090db22b3c20a855d15912f7667c93eb1a3210f46758d03091620043fa85d70bb21b8436c8bdd17c94fae23e843d19d6340c24582410bae08d42ec8c3d0232112c2238c231a26041cb33535d84c6029440f4d0b975a31dc26a93eb1a360d2c9df8c5909ce342a8bac26122e92eb699b8cdd087a33ac99b8cdd26ba340c2388cf90bae17642458bad26ba4cdc66e847119f2340c245966b0bb259b45eec447082a344c2ae8bdcacdb340cb3686d91a3159b699b8cdd08fa4d72b35d33719ba4d7423e88010fea1b829aecc3d00724d746118d032cda3374311966b0822234c42481091937031c9a380a719364f6c67c566da6ba112c611566b89aa4fac68d93bf1a1613642268d12a7d713c427e84e51a2631649f58d0aacd3492c49e5667957e10542ae8abca6bb30f401c82b3020a599c67c80a7018e323c9ae5667a7b6326c49886230c3a33742378d18991f175c2ec805900b6323ab32c48b155156aead59374aa6f202ca9b5663808200fc700488d911a0b3ab30c5bb049649ca394c23107e91c6e394871b0c2915061a48540a52b097494a51c584964712b2fc3312121592e0f1964aac4f010cb13565d868e0cd41e15575aaea4242b2dc25d07d9127624f849d111158f6b1e84a4acb3) (ReplayFast.packedGroup 6 0x1ff425389a5046e1fdc2d389ad0e6e05bc6e3835f115a092c0e7933f021a267a6e4c6b314a9371e2ad8403080e4d8cb749391134215b451e40059c56183c2fe860b080218147008e29042a3a8c74f832f0676059474d89a90ada371c0028ea72d063d22002ce011c5208547158e9f06763a6c751860b0c0a05942fe860f135215b41978401080e001474e8dc91e8e3cd601c966a800b187c7ad86e50e2643bc49a800528c9371e20084071e7a3cd46e38f3b00764fb274dce291c56380410a8ea30ab616a40b2833b065e0504b748e9b139e15b44c94e9b8ab65ba4201840727223d0c79b93811d353cde0118605079a0f6c08682a11e6e1d8c7538f03054e480a7a1c55b2dd2100479a8f490ec60f341ed8f37936a29ec52582470b213a7e1978e9e8fd3241429a853d0fd13a7e19d8f4308063d6c29a8e9f1e6e3d34020876327d93d6e2038f5a9d47156c015801b0806101c0b6832f26c6296c7a193d50a6a4e0475153d5a7023a7a7a1c4010806101c7a385351e854d8e20184072dd538a6700855b22ce38a41a98e2b0732445eb6789a69c53156c8b38e2b222e269c192860f005638a42ad818104b606fa88bce2b2d9d38a61e683229c0338ac1a48e009c4f066c8b44e01867a0cc420084072db238a429a8e011d3a37247138f350072578c9af819b109e23bc25b85eb0562420a700d6d92cc6445c71296851c01445e9c08e9b27aa4d7a714c40108063d0c74f8e291e6e598c3119363222e4d7ab6cc401080e3d1c7adcea32d0a3cea715c4072db213642798f5b06920cc47154f5badb213c426c8401080e41041978f5aadb3100420396d920820cbc20084071e8e136c7a456d98802101c1a483311c4e13747a34e698802101c73496d909c613e47ee4e69880210142038e590a5639a473c8e7f0b0e137cb8a572385620aac7464f1f8c463c7ab90c87f05155c7ea47958aae3b0434512571b871645ba450c12907560c444509120ae1702fcb8548df891652cc46f939aae334f7c205519782ca14b24ffd719232e27fab8cc9ff058e562ab8bc3c925dd485e12f8039014e485ab8aca5d274a5b54b768a62ae23206c882492b9016494a004c61b0ce21a54492892b11aa2344004840e93ff5c442018405266e3b9476d8eeb091627fcb89c6cd23ae27744f7897705fe2842b88c0cd080210147e684031f823f5424f848b13fd5c3e08682dca16700cc30e90b304e95c264059186adeb206c1f755078c3624f23f2d507054a1f92b79c6b30d62295c3668a2cadcb101420387ef102e167c538500f880210142038fcd09ca403ab66c695212e24f274cce9901055aee3fb87ef0f050a2e31e828aad4f3a0c2739030aba328fc9c88a6aa09b009c200801b080a12ac4ee8a590d4e12048268484a88f277440e91832a3626442558a58a73b0f8c1f28a1ea5ab1bf44ed5207ac76009c20085d101aa340a8ebc403080a5522826c5d101b113063538401080a1302820c55b2ba1279629b859493bf1004202848093bb100c20296d6821b4a9c08649b98d1e5b9236dd6ef2de62742309c6b109521b6a260c5cb09010436820810d0c2613021e7c3cf2d99184e1ac89770d9a008c30289dd2a76271425589e5053e26e483b89df0466184c4c949e5903a1b0c013860b072e1d0ca2394a893bf54a433289ce93bb27744de89770b520f64b028175049a0f8c1ac86cd004618142018405080e44d482692e5072e1fc43f787f3053e4e74b5382f70ab2036cb7c85e3121e239441589df13ca54a453a49df8602277c4f089e313ce475c2c7882693bb25dc4de83d925aa26c489a839706022652260c10d12ee13043668403080e27749c887ed070a5aecb7a89cd13ca299cb02806300f605dc53a88050aca0dfcb7c9206adeb0c04b4589b8ad770e14013860b0d86500ca5483cd288f08cca2349dd9382095c1ec9135072e2774180921f1475130608684c11382268496ac3d9073244d2260c3850fda04344bb92d5132626e412d94a92de909261b3829e821b4104b84897704921b34201840713fe2874070810d0fda27dc1f184ab2422243c48d84c12bd620ac4ce816f02f647dc50387f10ab113062028407039e073450491f913f504364bb8a1d03d2009c00d80d90b5204344bb89d9232e1b344ff80e10492183c2fe860b0c0a041418081091422202c908891b1b66456cab68d490562069450285c11412073caf589f7098205dc2b192069b67096c309c399295104364ec91970d9a27fc0708a1d04920c0450884ab1016043403d82ad056626746d996bb0c255c364d691f913455c2e200840509095c26a3f951b102e008c30283db070a0fcc14f8233019a0bdab83c97b27222612b82c22f07e15c0e2b691eaae03203ca7e85dd12d61584b708984a5ab095c96a56e391564af2a3fc3db2c35410682096e2a5cb203c4088a7487bb095c1ee9144a0835bf412b80230c0a410414f92d587b24b92820c257004e182c82083f507da1fcc1e796fea083009c96a823904ae182c0e483d928fe1fcc82096ff85be0bcab7ec257072e0f641f656fb8802101c3968528adf312ac2578a54adef27049c889c8adeb0c044e6504b8796412ab79c5af14e15bc62b18992a74b101420393a4a983205c1e894c1228d5bbe2dd85ad13955bb62dd85b7138d5bae0c18552add31d3444156e782d2))))) (q (q (q (ReplayFast.packedGroup 6 0x165e89e853686bf14dc002855b0802101c1af8a5b0a7b05942954537800a156c29b853d2df619d229ec0050ab614dc30785fd0c1618144d4856d2df629a2002c0050be6156c2008403089e02749d78c76800b17cc002853d0ac626c42ad86750b2e04344cf92d705fa26522f9c0050a7a17cc33286758ac2158c4da45f38cca156c38780050a7a19d408686fd0be6158417d8a2c8ceb001429e8561131917ce002853d0ac2279a002c00503d2156c9b196e90f5100160028027003603642ad88830ffa1fc4b74800508fe460c3708c768a7b19d400280270036036412e855b0c1e17f430584010c0a100c2278099135215b49648a688a771de41f844578dda2282002c53d000a158450340058a7a14ec2f980050ab6115c5348563136a2e5c0b289e722ce0d040e08099131a500c1808a7488af14ec2ad84570d5a158c3348665132a26c408682fd133d1ab629e85f30cd219944f08a672e220c044c2453d8ab61d1a29dc55b0d5a14ec29e9363222e1ba62b487168a77157429d46ad8ab65ba435685378c1e17f430586050a6e296c2b489a88d5b0e9c2f9c0050ab61004203834706720d148b390412d9e269ca4781c08a73232c20643958f721e2c3c48a46800b1fa400285610cca2862002c5f30fd2001418585a90ab6100420184050aba15842b18a5f14ea26c42e585cd0b820e5453c89cd14da28ec405824b039e1e241f1817b090a113c3478099131614e435696f88a731e2412585630ac214cc2ad91db021a0f2429c86e88be71fa4002830b0ac2158c2f9886105fe04344cf93af1459218640885630ac215742d48403080a25ac4c68983072a172c2e685c112f626444b6898707c605ec3a2824b0f12073c43089810d5b128424f80db0d5a241a430c81109521ac443045f38fd2158c2d4855b0802100c20291d7089e121404c868f0a6e26942f9824b0c251fa62ad8a070e8f5ba49b187470f531ea42b689930ace17344d347a9936a38a44e747478806156c44187fd080a101c2a9823d094e08dc3fb85a71b8e0f8c39b93632dd216a43a387e90f524b942b68a6f14ae29ec53a96f30f1212a4430c91f122e59f23d4d3630806101c2a984010f52113a3f4c401080610144d2824b089e1214347861313621ea633386bf22b51d1e2ad93632dd21d1c4da85cb0ace269a3a3c5cb0ad25b3a38bc567136907be17f81ee8e1f10042018e9a86bf183c2fe860b0c0a15a42b389a9275e29a202ec16507320d32002c35f00ba00144e486758b9a581429eca5b0ace29a2002c05d000a14f42f9855b0cea115c2b089ce8ceb00142e6853c8be71734b78453d8aba14dc1d3853b8ac2298229bc55d0ac6269a22ec399037d115e20084070e5a465a02ec05d0ac20d7c50341ef821a289a095c6cd144901761af800500ba04ac2ae8a612d9e0e9c4d3412b8c1e17f4305860514b629a42b483a7135101761af85a90ab61014203805d0256299412591f90b862914535878b25be202c1e58591117605044a691670e061eea095c05d09aa00140958401080e07bc29a8dbd270237820f7c401080637749c08db8825713542008403080a101c29b812b03de4e047e585351f7507be2018405080e3b5429a8ee2825707cc26a8401080604ac29a81ef0a4a381c9c08e5083df14d426a8401080607bc7638f351f8d07be05384030076103446488d508b617a42f890ef23fe3b7a095c4d50802100c20386750a4a04ac76c93811f7d04ae05381f303de092c203853b0a7a04ac405845700764e042068ef5119243bc46a93fc88af029c20084071d9a335c7f080390f52588498488730be223549e9845c82571004203812b1d9a3f8401c86210e2e5882095c0a707ee101c01d840d1192233c46a893708b6115c2f485f10be6108c24a870f103e343c095467583e610042038e572702382a29bc4d50806101c45680a70e8e00ec20688c9119e2354477893708b6115c2f485f10cea19dc29b8f9d09163ea229bc24b09aa16a429a85370972331c091812703fa3914430852510e23e7c405870e8e8f100420184071f2a14d47c8405d80ba073c1af80050496156c2018405021a1d1c2b186e9136a28b452b91d704b60f9470080df0fd259341f847e986ee0e3c9478a3c8dd30e9c37489a48e8f156c5348a51074e1ba68eb85978802100c227866922b501760e7835f000a16a430785fd0c1618142e5824b021a38ac29c8a6914d6289c1d3878910164b741f286bb01d226a4487891b2922241441588712bd6165402e863b0dd21d1c46c842a8a73158c29c881d0cca46744da45398ac638ac12581cf1d3a38040708539074e26dc4cf878910161aec2cb87e9292114e612581cf145a29d49728a7b07ca1aec3c489070a7248da74ec55b0802100cb8889b51d3702642274e2b895212ac4f285631c0205cc53a83a7136138064c683a712d52796533817313091fa63f4848b24c9241e116886b123e241c4f248ad880610142038f990a6a3e8a1afc0050ab6100c20284071106154cb7493630e6e1fc43fb87fd02de08dc118823d0b4e129cb298dc706be22b470089b514de295c71589cf048e073c99f810d145938ae2ad96e926c626d4714c5690b9a5b3a700c0050806101c2ad936311061fc42a982312ca615b42b389a71c0217344c94e018ab64d8c2b68403080e154c11e84051106) (ReplayFast.packedGroup 6 0x38406f89c50d9a26fa441c1c703a6270c571951d061654244e046ad87ca1ab2430d51b12dd1fa612794d48f7b170c9d245cf8322173c20084070e625b9a0c9c403080e1cf40c947ab8c1e17f430586050806101c39e873f13524e444d0458b92861d920c8c1910afa0d7a29bc377103a018a1cac405080e5c320c8c99d143a0e540c885370b1628223d4c0df130d1d1e1e5918a8b1700142dd880b0496178448890db0802100c202840723f21704297926d0b3e05040e3822f046e1fdc3f781fd0ab20f241e58a4507e20ddc47845378a6e0f242dd880b000a092c2f08911125e1e243de868f039e5c2c8c34537821a16ec3c4880b039e17cc2c580050b76202c12585e1122e14da38bc403080e28cc9c88a508e1f100c20397068a6f04344bb853702e628422f9c60f0bfa182c302956a8b17001412585e1123627bc1f280df210a57ac0bb90788a6f27bc1f286b30e1e247a1cac1910802101c29b8395132514de0c88401080e14dc1ca89ce8a6f093c50e880b032200142008403080a101c29b885b10ba23ec48994fd0bc216a429781690dfa5bbc8fc926d0b3e49544e182370fee271497f8559091e509c4e44537943a06442008403080e14dc9c8858b072a093c40580050802101c37e89c902ee165e0d081410a5e16a49f8458b86ee5a2c4de45378a6e0ddc1be968b138114de127880b000a1004203858b0a5e16a42f08913128614da2c5c005028205a40d08175138114de405800523d6100420389c1072b05a42e6852e83db47e452641ad8806101c0bb81752ba106460028401080a1c0c0c88a7b101e06b42e681ed09060354afa899113ba27c452c41ed9226250c0d183772d1506b60c88a7b136e1c0c4e88395101e093c0028403080e043451783e5035a251c0d1837f06fa27a451f939114d605dc0f6890f0a6e494c06d80df01d2264452c90450b1514de1f28a712dca49b42c581c71322037c41541eda9fa511cafa41ad901e093c0028403080a101c48b89ab14e249b42cf9255038e08dc3fb8a59267e15640bb8a6a8347203c0028403080e1d9ca3581938e7e57420c8c10d035a165c1ca8405080e14dc2cf86db080e10142cf84d510161c0c00285f3079206443f8881d032626d44d68993133e26c43c489ab07960f94359890f10e21cf439f87171341064e40e83c9080e10142cf8141080214ac40580050c1e17f43058605049e178448781a3079607b4ab58005049e178448989430fe2064ca3587670e7e1c5c2b88a368e2f100c2039391070a529452246eb8806101c50f9391144d064e3f8837706fa064c3758a21294a287a375c7f1000a0f9484280db01d2411452094a51465068e4e789bf1396273437e83e50f1257c20c8c9bd0e0617cc4ce83c91016009c30583cb03da44140c8839707e20b744fd822f07890646002915b0322068c4b789db01be0f9484241a3a2b60644002824f0bc2244c42e86eb145a25e41bf807b03451bae1f28005049e178448989430e06456c0c8908501be26341bf8768832310040c981911aee36341a093811a9914de375926d0db6267438187850a6e0f243f7860f0bfa182c302956b10161c0c002824f0bc2244c4a1870f2a8a1d9a387c73d0e7e41e237ec403080e1cf439f96f68dd71fe43c287f71016100c2028407038e08dc11c8559094e1bac2dd8993139e26fc4e489c5049e0f940bb873d0ce91bae11787ef0f0a1c0c29b83c90c0a0fc41cb921f21991ba61df83c1045e1fbc1f846ad821a26fa33ac6bb26f917ce2008405080e14dc3c2878b0f121e1c2cf8a4714de272c4d683cd2a72050c7cb8fa51f66235c25c45978e06173433a96d51016001430785fd0c161814ab68a09049e1e242f08911125e1ee434789de835b13541ca81ad2daa05a42f986751c9a0d1c2cb4675adaa16b4504463b94ca4e4451c4639aaf624422f9c5f32daa009c3058405080e28242d68e7b1cd638b437688a12e1e38822f9d6d5066a165e2008a090b5a165c72d4395800a14644ff41ad8e061354203835f0a3e06b41e48331067a0e5436d8e7b1c5a04a429b878926fe1baa29bc0052cc249cc1278992872b202c0028403080a101c936859f046e1fdc3c2855906e259844e489c11326273c0bb873d06fa093c9a641ad9016100c2028407035a391c7228c491c9239342dd96ef132649b42cf824f038e08dc11c87f70f0a1fe42ac84a7139214fc4e241ad90161c0c00284010806101420385370db639ec72d8e6b1cc606b41d485f31326272c12787890bc2243c488892f072a1ee22f9c4031cc6101473584011cb6101c73d880b0e06001412585e1121e244449783950f721e24504439598ae1eac338861b2702383c19a8e2d04ca50b431c863b10e106b620086db1cb6202c3818005004e182c2f989a31386291c12781cf1356043448882e121b624bc71081fb035a0e522f9c6db0802396c013860b021a0b8471083ab1c5a0cd42cbd3811c1d14de40580050806101420391f924da167c11782370fee1fbc2ac85970796264c4e785371391165e40580051496268c52285378e7a05dc127965326990d7e4ff80058802100c203855b000a0d7c441855326c61fc41188537222e14a4295834906860fc229bc55b06be4d8cb7486e886bf0d7c29b80050ab61004203855d0ac2165c29e8a608b2f165c00286652be9)) (q (ReplayFast.packedGroup 6 0x291c38585b11fd1220e30785fd02021cd409585f30802100c202840723f249545268a410e164502413c60f0bfa040439a812b0802100c2028407104e45042e991f9148221868eb89dd10b725f42578a48904f040409585f3080a101c3858a4d0bbb47e42e9453d8c1e17f40808735025617cc2008405080e14f47e58fd10e1613842748a4d0bba394c8fc8a71096a29ac2e9863b8806101c9c88a3f000a057c4db87bd049e06b41be91b08a7b183c2fe81010e6a1014203863b0a7a404c26f85dd0b8e183c2fe81010e6a101429e863b080e404c26f85dd09ce39b410a8fa70426100c7f88cfb000a405c20084850d1e123c0da9716891f17cc0808403080a101c2c193912c7e209c2f98807091e268451c824f197e46ac4a8448f8be6201c095873f0f9a26941ca848f224a32fa3e6c73f0f99209e00289b7147e203c127899a8a7b18ec30785fd02021cd42f9800508061014203870b0e1a13dc80784e509fa17747f78e670a7a057ca5989b70b06232429993910f7a208451f8913217a5b8a31dc60f0bfa040439a863b10b613dc413485b8c76183c2fe81010e6a1014203901309be209e2e985dc8c77183c2fe81010e6a04ac2f9802b0036101420391f9149a270c38585bd2026139c736824b02da5b84522873d1b4d14f6202840709ca14f22eec401080a101c7e7901109ca40622a4c80f0bb90b862008405080e3f242729004844b100c2038a45272228c20ffc7f70fb904ae09581ff137904ae1128101140a5b542f9863b0c1e17f4080812b0e6a0ea401580270c16100420284070e1616dc8b58549021a0c8c1708f5f1e660eac7dc821109051f361be8e10844b16a42f9863b100e1e2c1f08101000a171c11287cd03de20f40868a4f144a1aec48f89170bc2093cb708af68f9b16a42e382250a9217cc31d87cd0e7e27da3e6c10d0b8e209c3e68a290d761acc52989dd14d9209e38588070f160f8400293fe8f9b04342018405080e1f34b1f87a91b92288a3e6c1d304ae16a43c589dd0f9a0f2490f47cd903a1c2c40380052b021eec128895312aa250c48b88c5110e17748e98377091a53844c042258f9a17cc31d88070f160f840808005044915262f9863b100e1e2c1f08101000a100c2039391104e08960f78a5d14b6074c41e8a4f044a247c35d971c844b245c48088c50bc217748e982250916152241ec0050d9a475c4ee8a251306297c48586b32345209e201840727221f3650385f311fa28223dec951049e5b844db41ff83fe18ee0958a1c83ff07a408096ed04961ef431d8101149e07bc2f988072e3a0f2c3c581cd07c2100420286bb12462484433892f03fe26e4b6f47bd8c76040436691d713ba28944c182ff14bd1e3e52791d7130518ee1e585f30f1600143859660825758ec09541ef8be60404201840703dd04ae095840508021a9c24085d1090a009c00d952101b104ae2f981010806101420392e50256297c53688fd14ce18ec0868a2b0d7658fc52a463b8806101c47e8a67272228ec39f878f0b560f84002840524fa21c44e6890f12a20944b1f9207131504ae97281010256297431d8a530d9a475c51482ff130d18ee1f080050806101c254910b1396092c0e6917112360434514913d01d226b494495eb0c751bae25a952a83df1cf439f96c882574b9409592a50f1e0f842f9810108061014203898311fa16ac4c2870f0e7e07bc438890f2e0212a4b1f898083df1ac435989810d9a25e2095c1d30f1e0f842f98101000a0944257890b121e07bc39e9181025507be0f785f2825721c435886b30256293a0f7c1ef000a242c48d890f04a2100c20387bd0f9a21c439b855902de213406f80e10dd51f3635886b30dd71c5c36686ea8f7b0014485890f0e7e21c435886b3021a100c20284072c7e288a3d4c6b10d7628aa2cbc48b0b2d1ab620084071fa613f481045cf9cee139472a45978802100c73284e51ca116262018405080e399c737848b1cc114f627e8de90426399a080c10114311306477930a8323093c95f4101820206442b885cb080e064420094d2820304045034491819a127a080c1010afa064420084070b9614f2080c1010c1e17f430586052ad907ee40789aa8203173c0c887bd000a100420381770e6204044e5824703f6216c48784910a5e05042c481a0892300142d495e083f706443de85cf0202272c1238177115223ec0fd849114a61b3451483e51056071c0e68a472a3a2b8c51c830b06fa5252248c7bd098212442c4c37f2a36278a260c7bd095213045364491848e53520fdd42703221ef408081fb0922294c0708987094e1fa2248c6cd23ae1ea451441fb81b6100c20284910942294a080c1910e6205dc2e7873d000a1004203880f049e04048eb81fb0b2e129e1bb95be83f7093c4078177000a216c42e88fb12264b44a1395e129fa26ac2c486ad138a124441e41018b9e0644127880f0e6205dc0028403080a1f340a081fb29fa209c95f8913121e220c1bb885d11fe24140e785af12c64614086819f284e0f2440b914500ea08bc119958b0a361f74b6987850ff24324253886124a614fc080898090c30f841f28a2083f707ec4b684af098227320fdc24f101e05dc00281cf135616bc489891110ba436c0d0819f03f60dfc08388608f9b1cc420084070f99220e48988ab121e25b435688831056) (q (ReplayFast.packedGroup 6 0x1447f873d0a8e05bc299894311ee040420084071fba14042c181410ed60ddc226825b0375064e4878905000a244c47f85f30e7a151c11385950f1a040420084071306064c7e984af0956297c4ee8a4e832703143d2861f2e3105e600289130be61cf4407858a818b0404201840703464e4406281ef0712160c1af40c5800a17cc06281ed032616dc2a48913128605e4407876483df100c2039391025617cc08087370e7a29141af831303a3464c2c141a3825627ec00285f3018a07b40c985b70a92244c4a18917101e07bc09581a307c61cfc3e6888706ee0dec08681d1123e1e241ca83cd25dd074635d87a925aa267a0d1c407080a47e451c810d0c1e17f4080873502f217cc407819303da001406285b70a9224444978cbf0f12243c472891311ee245c48d81ef00460fdc3028403080e4e741508a1f0d7603a491291fb123e115422987370e7a1ce439d8a372dc215644d0816f049e21342c781d109fe140c78d861b007e45d20c9c1790be6001406281ed080e10140958a4d23f229c42d585491226250c0d1860f0bfa040439a8403032628fc9c8954d14d5064e1be837b136e27a41e6966682f317cc40781ef03da031409580050802100c20284070e161c343838a4d032647e453885ab0a92244c48b88ff05c2114c0bc8a3f07c61bac535848f09ca16347de8493123d123e2038405025629348fc81ef03da031430785fd02021cd42f9901d0d5a174c31d858882f3101c2028a4d23f229c400283f708064e441898a6b096a3fcc2a38f51084205e44364253896a151c11391b883df07b4062860f0bfa040439a812b0be600142008405080e07bc7ed9021204e137c273902b0b9e094c403848f148247e42a48a530ba62444109892f090a1a3c65f448f8202100c20284070942127cb1f8239047a1fe42c185a7036606d4246d14b0ba5094e2018405080e293452c91f92c7e29c425a8a6a83df07b42f9870b14b21b348eb89dd145e264417f8a7883db04ac2f98101080a101c0f78a4314c647e44038a5d0f1206b40f6883d149d07b620280c5080207b47e481ed018a00142f9810114c6101c202812b148647e452e85ad0a92243c3c4880703de06b443886b70d6a25a41fb82530202031430785fd0e6a101480641ed820200142f980c514c6101c202812b148647e452e85ad0a92201c487878903de06b443886b70d6a183c2fe87350806124c0f68ffb0be604044b483f704a71c24382886f27c907b620084031f7906b61f2971c818b0404502859704a6139c0f681ad018a14f430785fd02021cd409585f30056006c2018405080e174c8fc89c310c229042458e6502da5b843678a4484a707b40d680c50a7a183c2fe81010e6a04ac2018405080e3ffc24585d323f229044ee954910b507b606285f30e16101c202812b149a47e408085d3035b03142cb853d0c1e17f408087350be6009c2008403080a101c0d6848b03da094c38584e509fa296473d84832a924962129c0c50c1e17f4080873503da101c129903283db04ac0808405080e1b6cb7681ec84a7165c29e860f0bfa040439a81ad091604ac2f98405080e5c4c52091f9091906b62018407035a13dc2728ffc835b100c2038fff09be400a062c0c504a606b4b6a853d0c1e17f408087350be6100c20385b7200640cc24588cb091b23f425a8a5284a71004202848301aa220a0d6c0c5025617cc38588ad149903162cb812b0be616a4062870b09ca13f452681d907a606b44db825302be162410c8a5901aa241a0d6c193000a100c203824f035a2544489885d11fe06842a3837d2ba103162cb853d0c1e17f408087350be600142018405080e12348188fff0916123c06285830a6658fc38b8a590f9a2692062c03f0806101c7ff848b000a40c40f485fd0c161004202818f0f7a367c0dc88271bee12140538109018a210447586ab0da212c2413c407042e5c5c7da47bd8806101c7ff805b0f7a37dc23f90350c36042c4b047bd814e1c3e08393ca891f165c201860f0bfa040439a8407091a3ffc6878005206207a42e385a90a7a10042028e7d042637dc24280a700761a3c247818f0366367c083805b279512362e385970a7a183c2fe81010e6a17cc273848d11b212d446b448d8b5210042018405091633bc7328213042a1214347848d095612a44c3817314d91236246858d096a1c3c0c98a6b101e468c3de470f8806101c4038cbf129a21c439f84ab09521c3c0b989e5272228ea2cbc8271142171c45088270a7a183c2fe81010e6a17cc2008403080e24043858a710b2e3efc2458a5923ae241e4ee8991095e29e22cbc70b0b52100c202840709d212d4535963f0c76165c52c49018c1e17f408087350802101c7f084050806450446c84b50be6235e46b89dd11f9235e2f9810111ae23f652c871714a21f34b7089a491af100c202840723ae58fc46b898491b304042018405080e294c8eb89dd2c7e261c46bc4af2bad2286413853d0c1e17f408087350802100c20284072daa22844568fe922823f842c38a5311972774afa48ad83b217cc38583d325e2220e4c8904d2be9209e29e860f0bfa040439a85f30802100c2028407104e220c45088ad0e1627448db85b31fbe3f0c25a848b14d658fc52c48ad8802101c7f48fe10b0e272c2de91b69143183c2fe81010e6a04ac2f98401149a) (ReplayFast.packedGroup 6 0x904039496b8c4a1aaa4b4caf92bb501be8bd9049163901ae037806a92cf197c32a861492c7205caae4959879a05ca4a2c0bb0d160b7249cc0f900590e261c4923c924704140198bdd2bc9247e971847523f103163c485ad10e2243c0624907819e0452344c6890c2924060189378800b0014b5248fd800a5ada38cc0050e3123de002926e91d70014b0e4661800a198238dc0050e35239600296268f3300143cc48df800a58ca46cc0052c95235e00295f8919700149194749800a1d22459c0052bd122b6002917891430014ac24887800a5642010c0050041220e002948690db00144fe4861800a4ac242dc005291520f600292e0905f00149634827800a430a3dec00522611eae00291328f5300144a24793800a43e23c7c0050f251e3600290588ecb001482b4729800a416a016c0050059185600286148e2f34546808cdb19ee1b64a9e470d800a0244b4481188e0f24dc42a91188dfb0fe4a59803b237d1bae30d89608b1f163c24246db8b46340a2fec24b0bf91b3e1259708804713b401146cd8c36237a35bc81d23bd1ad6020938a8c2315d4b00431f8c220c7a356c81b2d890ed609c83b48cef1e54aad463b903a42ba1c7c38f2ce906160c28c228c1f17048fa44698d8a11a2305c00505c6101c8cc40c986f20322302c3cb2b1117fe12591848bfb202c921417184ca05c22f9c03926490c7e3a9831e8b9f1ac48e345c789ea57122cbc247217d164e8dd8bfe8b1f121c2e3846a8b1703c444442258ada53f41be82251225017602e84072212546ca58450389aa480a202c6ed26464e1202ec05d080a05cc2818606880b0174126c25d1ed1017602e85790b1e27ca02ec58b04da099c2c994030a0601741a6834f02821c0c2028989135e29cc126817506fa15b44038966880b164c133826d069e0d34281965102d2050402e858b142a26ec4cc84050b7605d41be856d2a85164e1cb85788b1715e44c783972806162c53b458f84da09a41c6836f06da1fc42c6c23107e1162e17f8406874b0e94b7a458984ae48c22bcd4b1080d1526117921e8a8f096c8a2453d855e3a32281d6050a0501761368267073244f402e8cf88a0709b4133839b074e0d341a7872d005113fe3f99234894f060c2bc448f85e2114e3f9823307e9101e20389d513d609a413592fd05e21fcc5d9440793d609a413590a713d609ac13482f104660a8c9648606880b12bc4b944038bfe18343554401887a12021fbc36f06da1fc43944395849616ecaf0435f848e4b7c2dd88c10b22245c0cd80c485c31fdc3f883cd2e0a0f0a112c73f02ea21744558943034254243b38141259d07ee30f803506b620bc14541ef8c8a0b048a841d98dce24e438941ad87860efc0d2c6892879068eb01945b284d064e2b38b72829b00fc0a68410821b38644ac90412d4d00ae002879b0f3e5842013c673265d008e27884db1fbd006e27684eb09ae3f82002c00513fe008c2bd8a05000a27fc011857b0b02009c01584010036101c1cd960502da1ddc68c4027821a0ddc013410d804619a4086417990360fbc19696c2821b276401182a3021a1994a4b412b916621d2080c7f90fb9031640585e0804f57fc011c12b004e101c202812b23f2064c011824f0be6203c0808005018a271c37e817927de2542062c12b03b2031494885d12d9504ae0c98023049e17cc407818f018a04ac08080050806101c52189c3034658ec2e88a470b562544489885d128606940d081411cd2160c1ef85332dba08942ac873f0fe21fdc71d8766834b03141bb83dc832717cc4078023018a04ac08080050326290c8b8963b1226291c47f81a32abe0df468982248347008c095817502ee08920c9c407080a47e42f9880f00460404002810d004e064c0d68a5d2da2289492980df01d21e3a0c9c5f3101e008c0c78101000a100c20391711226250caaf81a502de01d4ac585830ab21cdc3b5402785c20312011c10103de269c2f9880f000a008c06291d7240e264c8b8891312861eac253876a80470314b1d812b0be6100420380230ba2064c0138a4712fa268c1af880f0b560944b708fdf12a22914489873d034613f40af8e7a804f031401180270c165c3c917419382022812011c0c52c760404011817914ba16bc4e341798b5616e44e54023818a58ec2f9802302f20014407895122e209444b641798be604040028a5d03f6271a011c0c52c7617cc080817906be008c0c981ad14ba260c4e389a707ee533c51a825b071e0e521fbc0db2d8d064e0118179018a04ac25a8192872b205c1e883f0804705e41af8913128607bc2f9880f018a0404002860f005617f430586050036100c203802286bf0314b1d812b0202290c52389a3096a5b845224179818a04ac0bc913d134505e64898943018a17cc08080050c1e00ac2fe860b0c0a006c201840702f2203c0f7802393521eac0b6939100461d9c170c37707a2586a011c101134e1c0c17089a1004610043028407072e043414f89951c2e267a170c0c507aa1e5c013810d102e0fc43ed822f252654920d1c9430be600143b24179818a04ac0bc8193a27a0e520bcc1790326244c00288ff0be61cf42a38227121e24142c985950cee068c2a1853305c20014013801b080e5c7c80d8ef309160364ad580a71be90b86080858303df44f406241ed806a3a620d1c5f3101e)))) (q (q (ReplayFast.packedGroup 6 0x21bc33886731939144e68e87b506763332200c8290fea1fec2d487d90b6611242eb85d518f6317c63c8c410c3226d413087b112962714636840107fa21a446889a318d6272c63485130a3a31c44d08c750a6a2ff24e5c44909aa102a4e2cc7b18f21ec44da86190b5211244e28c6b087a27262208487132a271e3049438938b252c13089c6905316cc0a0882918f6317c63c861904c21ec44a589c3138a31ac4e3c3fb0c7a42a24e2c4490b52110493449c38dca1b9c4d6c9ad18e110062d4863d080231aa4a5c6710ce631b49ed8c60905320a430e86211a3920a6414844909aa4e044d44829828211242d49503007a20a46458c91163231fc373894b127621f413b4829807a050422485a9082a4b6c9348829163211341548c25182e303c37384129383175c2ea8ca721e233d24dfc5d70baa32bc8788d0c9053112426a85a90a5e2c64900827519c2337c65188790f621b9c41449bd84e621e443b8937125226de38a85f111e526d637186e5278a31c24d6cb1918c526a620a8ce0934b1054224499f824232c22d9c7f5046a0ce41f944498fea08d422483f48b0f196430a4449889216cc4d28779058a267c4d285d706860e742c1806f19b63154a518c74889326944d682a30892161c35389a90ef24334321913d133e175c83849a98fea08d44d689a5136a161e4d685a90ff61fd41ed87de889326a44d28449135a161c2eb89b70ef61de419e8343227a01bc62a8ccb03ee2cfa4dbc9b70546267c4d289ad0b52121c24094390e4e323a4dbc9a5135a1fd411a89b58fa60fc24d4c9ad0fea1a9c40086e0933f26944d685a90ff6090411f87f5046a08ec3198447133e112c0de89a9136e0a8c4da8c2118aa065c3a58779068231d41548c8d067a48a48b749b78b6608fc2238235133e112c0de89a9134a090411d89b5184231540cb83970e9526d62eb806f0ef226c4623819d181126c60cc819b182526a6224858715b916ce22485870baa16ca0c9c5d703262de24cfc44b133e111c4d2823f046a4f824cfc447089226949df89ad0b521fec3fa85d70baa1764393834900de1f7c23789b7133e2f6a2d9cb330b5e2dd2224c9a5135a16a43fd87f513521f7c22484e309ae16cc223834918a926ae6538ca9091632922d9c44909be138c3fd89ad0fea16a44d487df134a0d2462544498ff626b43fa85a913521f7c4d293bf0892336427c85b2889326949df89ad08921fec3fa85a913521f7c2d9c34918a511264d285870b664efca288449183e33fc4d58c3908e233d4245843b19cd26ae12082350baa02fc0fa8107022a16ac54949a98b0e16cc4d293bf135226ac66c846f19ea33fc245843d19cd26ae4d689a50fa64efc4d487f5046a13e42758c53136234224d4c9ad0d4226943e985870b661fec11d84e309ae137c4d489b5004a26ac09883c305be26dc6628cd11946115c64b49b7887a111c67b8d01091633a24dac4e309be26a42c385b3134a26d421e89b718a2313c2458c4c936f112c11f823500a2111c9f0816c936b138c26f84d7135a26943e987f5046a312c66d89b1a8760fc24d4c9ad134a1f4c2c387fb04764f6c23b846f078a325c6628c4b18660cdc0fc95c1194526964d685a90ff61fd42eb85d50bb21f644d495fb08de009426689b1134a344426f8ce0934b13844d249ad8b0e26d44d68b50936b16ac2ea85b90b6e2d5a4d4c587136226d44d489bd0b6726dc2d989be935333f427089a8937f17542ec85b9169526f624589bd09c2135c26f8cf11a2e10ec67049a999ea4f0c4d449bd937213b427b89a927863424673843b19b126e668890f719e126de2ea85d90b562d2a4dac9b519fe4f0c68389a989f626a24dac4e11a0d26c63fd87f50b52161c4d68b5107b61f724d6c5870baa16ec5a749a9935a26a24d5c4d709be26ac62a49af847e08d43bb9153089a06ea4d6cc5d09ee26ae2238c4a935313b462a458787b2161a4d3c78300dd269627b8cd88b0f17542c389a5177a16b45db49a58b6e16ac5e249a38b5210022dfcac70b6e2b522c3c5a9046a08ec10d93c3043a07a43fd87f50bae1e943ef87dd08ee11f41a585bf0b0e269466d45878b5208d411d821b0ff61fd43ee821d0fbe11f41a581e927861e9423b86a70b7e161c4d185d709be269c4d2899e934f17542ec8bf117b5161e2ea8cf319aa33fc2c384df176d26963bb815f0b05268e9e185d719b2342463886230082103ca1d84410eee11344698cbd19ce160c60f883b00b6063c15a80828b7f176c6798cd519fe31bc311804109d6161c2df8410934331b42c38c70933f33dc2c38d08933b05a4b5f499b847e08d43bb8779037d26663fa823507e9265629893c50a51264e37286e71323336458c8ca292ab159c8b8495381e2477425248c589a21bcc3c887dc8d8b1ff43f986c90d8a1cac3c14745867a597a129c955118a254c47f82528b1b1d14a9542e1870a0b84a5283710fde16324c7c69f0d4a18524c6c6a10d521d224c5c015003a02dc04f81b72ba9018602180608e571cac38e861493132b9c5bc856915d9261e40e86f6930b260c58a85611625260e2b193f69303172c037497d807e10324bdc2c50c6d25e609184e7096d25de31180411655104e30f84f70f624f7c209496f92de26ea4b9c8732b2d15e62bc840712e60bfc3338a0c92df0f6402e496d847e) (ReplayFast.packedGroup 6 0x90411f85d7046a08ec62389990e96146c50f8583031e111c65a8441196e288c159934a944720cc43a82b31e3d28860199368943f054c5678c47282632f4019875d0eee111c6618cb50dca56d24ccc153159e504c65e85b318ca266465a84d9270126660a98acf08da11e423d8cb9198230c464d8cba8b6716cc4cc44498b66112250ecc27183e139460b4a1982a62b3c11a823b0baa174c8708218942b486c30a470f82a62b3c2398cd1014e1c3c66a4a1182a611e45674a09846a1fd41f94a078d3e1b82502cc1721de309a4ffcb19192927f61fc83fb199d27ee2eb85d5181e43c460f49f7a89201ba093cca3024e32124f9c41500dd1dee0a98acf0a321dea3b0c153159e14642908cda896f01940934427806601641548082824f0afc9d44125980a1b940a9941113c2016c89784b7084e01fc3b08125024e0384255825122ee178a4f8c05900fe041c63749ef963232c24f5c105154527a623d8c30935f054c4d78ace93cf2a142b08a8693cb302c6158153159e090411a85d90a4611b421e8c6f022a31b46358107274d064e2eb8b7d032526be28c89ae93c70b541e249e198e214d4a0849df996a08fc3ff8371194607bca0a8d0a88931fd411a844893bb013cb0f49db8566480a0a9c153133127664ec803f006a30224eccc4b0062305a4e8cc7126ae31024e7c35b1a15272e0ce82af25cd272630f835b03b1271e2eb85d90e1926560cd803f27291c3632184388b1b5c844394449868a0fc2202c2b321650b368788ce682a7101416685d702a609a422485a90fea175420a858d0a62517432287330e46007c15f916f131e42bc14e458d8892105416681530b520d0c0ae8165132a180c2eb85d9232a20041208235057e113c88a870d23c1101616685d70bb2054c8ca8449071607bc8f44401867649a2166c44908020d042028507059a0cf44e344058b1a11242bd815308020afc313916f0a0e191420a826909aa16a401e872306560cf44c78615090219b49ed84052c521032202ccd91946331466f8c970c3a0eac202458d88020d041668c41059a11346048449082a1bb46254401859a11242d4844d0af610540a98801048217542ec82bf0c8a10042418d0327b600745bb44018c8a09fc2d48401090245b48b086d10b1a272461386ed19c1272622484d5105218842eb85d9232a1bb46678cd51347016c15985128ddb0acc9b3458d98f650446058c6918de31b4620908f0916042c476440190021fd42ea85d9016611ac23b86e1191d0b36224857b082a054c2d488010fea17542ec851f0a120b3415f86e10902121c6479436859b09a43fd87ff057e19148b6858d131d053e01f814e82a7268c226844108021124283851f082a16cc26a85a9046a08ec195833d0436271c12f89c91896321466c8cc51946333c60b8cd5007a517c1ff81f70dda017c8a782a902a6334442793db10fe047440f8c971e2e0b3418849c9889213549ba80412406234c42c89c91396517c9a849cb99060aa460a49c998860aa460449c78892105426a85a9188231a46389455024626d601f93ba9347112420a84010b6613542d485d70baa268ca2e811f136a31046348c75007e231c4698859067a51540a949b59346175c22484150b521754a2e811f0802135419e89b518963214662803d03ee054c42a8879054a4be24dac449134b13549c049a3868610024b6c535217923ee62f8c7918d631a46158c7118ea448c29a94308c1b041cb34440188021fd411a85b586760fca2c6c3290e0110064d284010b521124298844d0b66200412087f5046a163417b811b0b6a183433381c9288116d615194970d4e54ec15185d507322b8422484d5288216d403d8c0b10534e0460b45b5956a16d4545460d8b5211242988781072e11242d487fb105116363ff823f134a11242d4852f16320dd425985310f02156c200837704821fd42eb82350baa1834226857d11f61a9c08d81c912da16345a98bfc92db17542ec8ad28b1b17542c648fb86ee090411a85d50bb22f8c08d8beb0b1b1cf42c688fb1282203c3b5458d8b1a4b4458548298c4a323c4b186aa8c1b16cc4d2844909aa341c66a8c6f1912188415292008a27042c85d4401889216a4289840119e210f430644018a2611242008415089216a43068cce8803144c22485a9081210043d88ced0c1b27244d144018802188422484d525d2233c49b84090a2620a42d4886912da14bc29484410c1925b62d48b19194a31144d193c5138e121a434c62127d1144e2008829089213542d4841f134a144c434862113961834625852f25d22c644da86e71889183622485a9089a25b42438481009202cca1c860d139b057401649cb87f611242d489950dc6272c31e8c91190a010420949cb8c42097c22484d5136a4ba466f8715126a21bc3388673138b33449ed8c96936b18849ef48698b6610044d283fb04be112426a85a919263474670863d2ae24ba446489b5132a1b8c43449b599c2113461389a185524d9a289c8290802269422484d51342188c4da8c9318ba017c289844d184e341c1549442936b100441489a51342188c22484d50082104446483fb04be16a43d88c9118b618f428985091a1a1b9424394590901268667087b119bd144e2d98401134a0fec12f844909aa16a44ca86e30a2655c43d88c9319c218f497488c910d3)) (q (ReplayFast.packedGroup 6 0x1e04667915300b6122c0c78abd0e1e01fc0a2882280ef01dc2238c3280ef01dc2238cde80ef00cc0a98acf0bae429443d8857108e01dc0f485cd0196003c0a5818f0f02160a03bc447214a21ec42388570c3a00cc0a98acf0baa142c3d285d309aa141466c83ff02461ee46689217273e01dc0a847b9a7b6325c8808cd48a17429443b89290c3a229c8e88c970ce24f6c66843ab81ce054c5678c070756305c281c46d183628446128c9b18390eae1d5850327010eae055874b02a62b3c60481b50f024f9a073c0e707563072281c153159e13f42738c272852307a1d5c0ab01ce1d2c2d983aa884f3c3c63143ab98de054c567847b19aa188c3c084c1084e0eac6288455031e01ec28191528983054ca078ace88ab054c56795b919fe50a458c8d071e1e32a2213c44100b633921d5c623073f0acc85d40e781ce06f460d85b318da054c567847b037a1bb466841bd82a611d456740e78156054c567847b0b6611040738c1718d2333c0c9c05b021656ea073c5b301ce4cdc60540e78b661d2c055943302161e04220855b02a62b3c2eb85d90dda31ac02d848b157e2b0423f873d101e1dac63c89470dd6245c12785e0815702ac0738cdb1a0216cc63a8153159e064c61d81bd08da33da0dec153159e326c23c8d148327039c5148cda81cf30842d98c750812113c20f89a1280d02ae3a580ab0326309c0738779047e175c11a95a900dd064e07385b3181608fc2eb8235032630240de84f5007a45ec1cf86e70dca27ea1cfc5b32612302a0c9c5b31816188438180e702a62b3ca098c1f0dca136c0c98713127621f40e985b31816054c567847b08f2301c8528c2483a716cc6058c17008228120c9c153159e504c60f86e50e0616cc60587fb0fea175c2ea917b0676057c2e987a50fb625dc23c8c1681cf16cc60584d5082a20a2072c5b3181613543818415182e0104604852d096627ec3738f0f0ada2812055c74b01ce0e7c07284d5015503962d98153159e1fec11f87f50bae08d42ea806f037a0e740af833b0686064c2e98c7b05521f6c35386a922de324a055c74b073e16cc0a98acf098202ac1a18523141102ae07389f70b66054c56785d701562c940cc8c4118ba14849c08c4a8157039c4fb85b302a62b3c3fd823b0baa176421389d90a1631ec6208c6928521cc419e832b0332517c1fc89e113a22cbc63383c318c62c5459489b322d20164427885110162f5c58783ab0c36207c072883303a61ee422a89f10156255a285c56302a62b3c2eb899f28520e5c4dc442782a62b3c28585211a2231ec62e81230a6a00cc0cc8151280a2144419842689831d2c1cf8561098126e657482a9270226e2260c56d082a16cc0a98acf144e27645158c7b28520cac63889d118c613044274a2b8fea08d44cf833d07e5267e6708c5d0a5a188c8b48b19133d289e1a18a0998f64e0467049f7847e08d45c949e9839e5ac24dcccd90a6a50221cfc7030e96039c0a98acf0ff61fd42ea89b906760e7c1ce815f02ca174c3ed84790d4e1aa44f2c44f0c8619aa1cfc74b13720ca40a0839f01ce16cc0a98acf0bae4124037852313ca28946318c69006a52bc87788c911de158498549e58bae039c1cb82b315d126e64dc870301ce08fc2eb8235037a27da4f1c9e518c526e60a98acf0bae039c11f8235282606f4037850b0b6626e44f189e5988231a40cc8f0e93c7039c4dc8153159e504c2eb823f046a06f4037850b2092278c0cc89e493c7039c2eb823f046a06f482489e313cb276c62549e38c42175c82481210566420a4dcc153159e175c11f8235282606f4037850b20922c6425985b318c6276c4c849998bf619aa1cfc0e702a62b3c11f85d7046a17542f586e30dce1b944dc81bd13ca41240378199073e134c285811f22d2264a1cfccab064a2822073c5b30ff608ec1c5839f01ce26642f586e313861b9c3728655137227940cc8a2113d232ac645826d064a4e64a408967003e278c19149e98bae175458c84d32b6631fa4f2c5d70baa50d24dcc153159e504c1948caa81cf16cc0a98acf1372039c4f2834318f6289c4f440e793720e842d981990ef2199463d89e901ce341a4dcc5b313721de463d49b982a62b3c4dc83431362289e236847b08f2341c67e8c3f193634724dcc4d50742054c56789e503321374a39847b28e2054c567847b08da090411a85d90ef226e467e8d07022a2a0a4f2c77918b926663ae85b302a62b3c3328a2713ca136c27a846d08f628944cc8c2918a2313c64d940c9333054c4cc8ace944b054c5678c71282631024f2c3a10b6628946378a2913ca31040cc80e7882a039a514c15308f62b3a512c75d1449289e38185b313623e2c6348a2580661884389893b10fa288e1598274943f332458c8ca093d3276c67049b182a62b3ca3989b119c2317426c94131a2126c6a398153159e13c426d8c4b282633624ccd41308f233fc6868cf5193630e23a5c235047e26640a081bb182616cc63289e9136208ec120823f046a1d2c2238cb5028226bc66184fd13b527a60198241047e08d411d8a1f196a27a441b8855088e1d2c4d38cbd024613740a849a782a62b3c3fa85d70ffe50a428589a693d300cc0a98acf084e320402d807f1976041c4f44a1f82a62b3c31195b9197a50a458c8cc31e1e327a4ccc5b318ca304c0198153159e) (q (ReplayFast.packedGroup 6 0x39e08a876102a62b3ca1480ab19b2176403b8445199e14d42eb805719aa1494625803701ce32d40cd935f1626214c2558843018d015e0a98acf285202ac66c81150a4a312c09180370a32135407383ff047e08d40c781bf02a20d044278c6911de097c40f80570ec213540a98acf285202ac66c8077088a333ca31805f024d04560a98acf285202ac66c8077047e175c3ff80e519b604546258445199e049403783370362277c1b888a503de236c4b68c848253054c56785d50e4e4f3a092c7f5046a054c56793d70a75045605580e519b6054c567942919b201dc2eb814128e611146678535022a1de44cd8cb503362c5a08ac0ab01ca336c2eb8153159e050405f823f046a08ec2ea806f022a15040ca8cde822b02ac0728cdb28e6054c567942919b2048c0a0823f0bae08d403793fb037e446c1a08c6881cf029c05289c481cb113403b40ab889601de0a98acf01ce01dc60b814508f6301a03bc0e70252308403b8377047e08d40e18153159e1fd42eb87ff081202ac61387830ec601bc08a941301c902ae055804101ce01dc09282a7181a04a46108153159e50a460f84d92596232446988ef10b2518c9af8c0f066e3022092c0e701560494603814526ce305a0a2c0e70156054c2818ace824b039c0a98acf024a11ec60b4129815601dc15880e7088e305c092d367015504560738c27183e287437281d281cf0494073807701560ad40a98acf26ce04a428d8517189633840cb8114825301dc05582b526ce04a466a80ab00ee0ad49b3812901ce338431081b502a62b3c083814508fe30ca0dad0bb0446016ca04414580ee02ac15a9367025200cc0738ce10c4209d443b892910f6211c41c812502a62b3c66f8145037a3344338844111e6333c662805b26964d2410b90bb031e312ca3d80ff2c55051661987b9090904a6223812580ee02ac15a8153159e04949b38cdb08f611e42368128824b1ffc03b83770fea039c3c1823f046a070c05582b50bae06740379049240626a408ac07701560ad426a920302a62b3c31092ed1442003402d9083281210f42918c4c81cf01dc05582b501ce049408a936719b5045608a8153159e14940a2807706ee054c567823f0bae17543e887770ba6452c2c14145815601dc15a80e7022a04940a98acf0a4a17540a281bd0426174c3d280330bae11043bb8583031e4d9c66f8cd1199e3354338848b00b64f8c9a54145815601dc15a80e7022a04940a98acf27ae0cdc24293db26ce325c6628cdf18664c6c651412582a62b3c23c846d08f6111c094411581ce02ac0a98acf022a11ec23c846d024a04a668a8cf71876326c680412580ee0ddc4d7411580ee02ac15a936701ce01dc1bb89af19b5039e0a98acf285201dc05582b50066045409284d50a42480c07341258ab601dc1bb823f046a070c2eb896881cf33640738c4b106e21549af411580ee0ddc11a8153159e1fd49eb83f081cf4cd4b399408815701dc1bb85b302a62b3c11f85d7046a302c05581c318ea06740738c41144a0454292806f15ee1364634843d0cca31ac6378535279904562d980e7188202ac6058c7500ee0ddc11f82350386054c56787f50bae1ffc3c18c7b00de41244e187630a463e2c63440e7815616cc6058c7502a62b3c0a080e7022a50a458c89e318f504562d98c0b00ee02ac63a819d01ce51cc6348031028231c44e881232b72272c42785eb13c25192073c5b3181600c40558c7500ee06741bb823f046a070c0a98acf0bae269c63884dd26be213c428882111de20cc4819335024a278463d8521162d02ae2d98c0b00ee0ddc0a98acf048208fc11a85d90156039c0a08197037604a421d847b08da31ac615811518da2a0c63741298eba31a43bb8c7b13865672073c0ab0eba16cc6058a250eee111c63d8c69138613947c540ab8b66302c03b837702a62b3c11f85d5088231ac1fd805b01563104512851b27ce111c0c78c6918de039c63d833718c6099409481450c3631e43e8848c828b00d40a98acf0a1630ac23f8c790dd6103c07f88c9103e0284b1540e7806a054c56785d509ca187ca4f850b119e30ac49b8213283a56b2055c5b3181601dc1bb8153159e08fc2eb82350282065c0dd89af0b0631ec28b850518d256f463840778b6601dc05580e7088e31a2073c0ab0e961e0407385b300ee30ac60580ab0e96054c567823504761754260844118d6016c0a2870f0c36187c63c8c7b067a06563e8944e828b16cc03b8c0b01561d2c0738c2b088231ac02d84c118820fe40178c0502a62b3c12082350bb2135428c850518f631c430f89c3293e048cadc959d1192234c467935d032a23bc42c893718c225e425c908b2b5a4f6c0e78789100e31b46378115014e14fc083897f103d01de055874b075601dc0a287810982188c22081b500b62694387d153031e142c22a8c508a17041c4b041b582a62b3c4ed8c4d09fa139c678942919cd0516073874b01560eac03b814518524f044ed414582a62b3ca09943b036a4f9c61c8c3f0eba13943728f8a80ef02ac3a580770f02111c2608c4a80ef0eac07380ab0e96054c5678077142230cc0a285190a0a338466c86210246054c567847319a20ff42208ccf00b6485a0a2c0e701561d2c1d58077142230cc2ec8153159e11cc66880a707fa00cc12f8241046a335408a81070882) (ReplayFast.packedGroup 6 0x88e05585d70baa27049a289ab09160b320f8c0570c3e00fc27e8411119e24dc464811d00ce0fe43738f0f024251a4ace871510de201c1428948832b051402b861f007e13f420888cf126e234c42c88c9023a054c0ca86e71e1e048448683110e2a091c4324195836a015c30f803f09fa10444678937119223544108077088a02ac0e993db138219c40f887150bde11340ca848b04331164005842883e306d402b861f007e13f420887b3143e1a3c469887d00ae4e0c03382a300ae102411193db090a438c4d641b580ae187c01f84fd0822233c49b88d310b22324477806700ee01d409186e5211656b4adc870712f2567412387ad12bd051602b861f007e13f420888d310fa24640da8145043208ec3d681f1046908ee02b861f007e13f420888cf126e01dc38a948f138508d605f868f00ae10243d98a1f04464f6c242422398c20cb464a421984c2015c30f803f09fa1044467893711a62164464811d00ce1b9c787812128d224341ae83110e2a091c1f1828303d60ec437e93a3118105160da8077089a05120f8c0570c3e00fc27e841111a6216446488ef119e019c03b807502461b9484595b912f2567438381f112bd051602b861f007e13f420888cf126e234c42c88c9023a1c0c03b84450156039c0ca86cd028a07bc1ac94bd13824f6c0e9c9ff193106d602b861f007e13f420888cd1252234c4248067014a427c18080c68253054c5678d1d08e633f2033c06700ae00fc20688c7211e139c072812582a62b3c68b94291a11019e03380770252523c4698859119220840928057007e050403b8153159e31eca148c7109ce27440c781b5089a31d20dac077088a31ac2eb8ae912da0b0462f412980ce234c42c812500ae00fc0a98acf025231eca1487770ef231c463a935f18c904a603b81410c560b1c0728129068e1c9c3968a1882531fd4094406780ee523c0334145990e4f6c63e4067824a019c0da80570c3e23241fc80771386074c63c894b04320b0462f82610289086603b844d00ae04944e1959d0eba187c38188cf126e234c42c85d701ce31d46388ae91632063c21341d380ae04944e1959d0eba047441080ab00ee054c56785d70bb211cc3128c6d09164fe462f826903de0b04322916f06b22dbc4c794bd089a158418b8cac80cf019c03b41b581ca065602b861f0e06233c49b88d310b233a40738ce7163232943738f0f0ada5672093c2c722c102ae05580e51a0104969b3805681cf015c27e803f028210240a98acf0baa12cc84595ad0a5a507a055c0e7015614d467f80e70156015c0a98acf2852504c58c8d07195231443738f0f0aca5672073c077088a3392055c0ab01ce01dc400824119e604949ed82f50229049602b80ab01ce054c5678cf3191211cc0de90bd1a0a30dc41088c92b29045603282c123b102ae2ad87f50bae1ffc2ec811501562c4c2b48bd90e5a494208ac5d70bb2156c11f823517ce04542b3819517b1039e0a98acf0bae175424a8493024a039c03789810b9a08644058127036a4844487891b1176088c5928b210f12074c11f85d70ffe0dc4185831325be2c32111c24b047e175c3ff85d50ada2fec0e795eb17a60dc4185831325be2f5210ccc010ada2c9a0dac5d70baa202c908890f123606d45928b210f120e140e9d419161106d612585d70baa15b45fd81cf070a57ac5e940e78ab6039c0da80570812054c56789b109b250a467f41b58bae2ed2073c05700ee063c11f823509aa059462881bf071211540f7862301ce0d0463741258ab601dc3fa87ff03a604940da8153159e175439396050ba5049602b840902a62b3c4d884d928e650a40928c5283a7135403b87f50ffe1cb40dac783071607bc073c0571a0e322430f90bd2156102a055c153159e08fc11a87ff0baa15fc5d683a10ba6057c0df4057815601dc02b844d19b5019e03389c680af039c2ad87f500ae04a63ff925081cf039c2ad8077047e08d42228ccf025206560b2845c825333540a98acf10021fd42eb81150952122c591924519a104562eb85d91309039e66a8077088a333c4fe8057136233844c98153159e175c073848b19a24f6c2398c9719be098c339861902520454037917b07161c4c0f78935190a051631e886e8253015c4d8855b19c201dc3fa87ff196a1e0c3b18bde822b015c6708153159e333c4d880e7091633442398cdf0c3206f461993db192e0294339826300ee175c0d88c4b013200dc5628ccf13fa015c67089930a6a1084211950d1321039e2ad80770fea175c3ff85d917b2158c2b08b112c8a2f7a02bc07702a62b3c11f85d7046a1764a1480ab19b2015c61981bd19a2039c08a8445199e05142ad8535037e149466a848b17b204a42b38be6828b02ac0a24115815601dc3bd8cdb01ce06c46259473068231a40c78153159e50a466c81231832213c4778445199e518c1958ca281cf02ac02b8c33037a334403b85d70bb2039c3bd8cdb032a111408a8ccf19aa122c4c141958ef2039e05580e7028b039466d40e7815632d40a98acf0bae039c03785251896066c08ac0ab00ae30cc0de8cd102a62b3ca148cd900ee175c2ec8445199e506c66a40e78bae1cb44b44057822a1cb402b81150ec2054c5678525285202ac66c8077088a333c29a80e7067a312c05f85d7046a08ec10c8cc503e6049e56f856d16a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca42a945a180724e7a2bfc0cf005901de38d807685031cfc14045658d7a281a2a0ceb3054a3c1a29fc68708d514ee80d8f531e5a3eac22b90068a6b05941a845179f0a3d8c3db8f868a173bbc77687b71d7d14163cc85a4805700ac0724503898611aa233c4670b41137608c94a7027e20f2260c1dd005912e601790b485030a041bd8f12896f08cc8fe449582ae0584305431391be4d82170c313079a0b82249d1630d021212246c4bb28d9078616981e1241a0bd222ec70b0b7a1efa22cc06d00d202aa22ac0350c1911260239670884f109c2248e7d09ee395a224c4df09c2397a213d58d1d0910963cb83d10fb9108e39188fc884303ec88e440d8ada203c8f5907d2d510d961b3836505060ffe05b80aa87e31e2c1e5966087d3095c9504387870e220a1d5c6250f5257b21d0d6c3044207c4344438b87160e840ce81991c050e8669f819b1a5d0e2e7068d4a80af015c4c3406b80ae01aa030c05700c10e2602b898a86bb015cb55430f80ae5aca166c057253d0a1602b87c48507015c1f4426580ae41b2130c0571a35097e02b8cdc8487015cb05424180ae54ba11fc0570ded08ee02b9608846b015c81e422380ae579a110c0572c25069e02b81a68433015ca4c41f180ae1be20e9c057104d04ee02b813a837b015c91141b580ae42220cac0572299054e02b8964825f015c3bf412980ae1e4a093c0572119049602b822081cf015c09740e580ae200a055c057048501de3a4878280cf015c13487c10f921a848a6861480af054c567807700ae1024055806701ce02fc01d8445024e04a434785b3188231aca0980e50d9a04948818c6d11f623249ed811520ce59bc6304129824e04a40ca844918f10656072812700ee019c073844500ae02ac01d8153159e11cc2d9812518d631d45128c6d081a14d4053848b1192208446a8425028b17b422c41298252049e07380570076188c98940e780ce015c073812718524f1c0728c3a824f015c09393370253019c03b948f1881049e03b8127036604a42d98124825301dc09381b30362054c56785d509aa084c23f85d30f4a504c02b812909b24d9c1588cbc8253015c0208128824f054c56785d509aa084c23f85d30f4a015c07285b3024a010409381299a2a519c83f412780ae10242eb90490e4e26c2092c06700ae289426c8c7481cf0494073806700ae01dc094861b0c3e0514620812718b5051603b8145058e4584a10414582a62b3c23f8c78825301dc22281bd0086019c0558057100204a40f7811506b205146358c6d18822894205848b1192047446a8d0b268a318c63081310162235a0a2c0770582438a094c077088a051409485b318d505162d98c5e825306f403b948f0156015c636840b21564fe2092c06700ae01dc0a98acf047e1ffc61494131872039c615833f088a30c41a58333186a30fc1b88c2f0c3e07bc616835b2c0e076429a875d285e30ea073d38100ad019e02b806709ce4e0407380e500ae019c273803f024a10344649067037a054c567847327b612cc03b84450812318447d8c7918565284171811481cf039c072805700ce139c01f8125081a23244778123136a06f403b8445066a04a40f98c2f1876518c61a412981ce0d1c1a080e500ce048c02b84e71996265465940e780ae00fc03384e7024a1034469887d037a11440738077025230fc852948f18f504960738077088a049467e8cf1028a06d2092c0e500ae019c2738077088a00fc20688c911a620844778859024a33dc671935f12da518c65c8c87096e329a092c057007e019c273840d11a6216443e8077088a04949af8145196e0d049c18c6a828b015c03384e7007e103446488ef11aa20840558535091607c44bc412580ae019c273803f081a232408e882101ca189c03b8445015610241208ce927f2323413481ef0c8a04541ac8d0b195a1bd419a80050e2e31d2033c0e700ee111402b803f015610240a98acf00ce186c88188c9104223540a281952852339c67a848b27f219c40f884591916074c00781ef089a32ac1b18125197a51cc7134195828a015c01f8067220623240738cfd1a2206544f7414580ae00fc05580672206234c42480e708a206f40a28c9d2d2230fa0a2c1bd27b6015c01f80ab00ce440c469884902a62b3ca148c992d2230e2033c0e702a62b3c0338129028a50a42398d0c80cf039c02b807700ce344458c8cb1032a232446381b5889a345a0cac1210156039c03b844519e2122c410811d11aa4fe40f88c93036a0c3a033c077088a02ac0a98acf2852339c686848b00ce232441088d503e206540e98caa83e317c42f7821880cf054c56787d10c4e50a403382a300ae00fc0a09375081a31c426a83471431074e0908077088a339c0558821023a4fe41878c8b036b0d640f7414582a62b3c094942919e9039e0a280570c3e00fc27e8411119e24dc46988590e0601dc22680e6828b051402b861f007e13f420888d310fa23240ca81b50b664e0c63141b580ae187c01f84fd0822233c49b88d310b2232408e86e71e1e048448683112b3a1c549c3856d0bf9065646a882100ee11140558153159e175c2ea826d061643c44df8ce708e618944e0822327f2074c645868103de191418b8614828b015c30f803f09fa104446488d500ee11142eb85d5028a06d40ca82630ce607c411181bd2771) (ReplayFast.packedGroup 6 0x8fc2cf47558e52155233ad16b12ee4624213454b8e52152c0394639901618e42f1417382e64ce2200c30b25bd0d967b593671d650a0e3aa80e482e7100412e89c5057e09740b9840104d2476412491c30d8603bc1b28282880336cc1c291910cce10045ac86650ce917f61e585fc8d6f3a847748ee11d2a115c75f4675880219d435b8b5e8ceb10045728b5b02ea0f945b4873f12b24a94a9d8b5d16d62cc43c58807048e073433a4a4f949a34fc1568e8886eb1b7c34f898f0eae07c41ba44019b661002526c2a505660ac46a94a4b88b20a7224cc65d0c290c5635f811906ea03ac136831500591006200881d0931286e6d082b31ded27e63d98d9c93a327446ad82a51a99270eb918540880305cc1ed881d29c205cc192833b12b2033412e86510cba27e408b924124ea046c200855b0aca034c4e144018cca27e412e8117054619444e2829f103a53840b9833d019a24cc32e82e90fca443423f840093f3199440e94e102e60cec4ac833d07920334499865d0ca201d4225844d088a27e44b7c68f103a25bc4c78057135a26d40868bbb081a2e524e1c173079224cc4e1868f12dd27e6780910d29f61594ab5856d2ad925be50d896f0bfa27e2524c797282d291e6ba82b31d652916a8785ef0aad28f65c6856d15dd28ee3ca80e493571fdc4d5492b925628f42ae8bc0925728ec5dd40e981d224aa521c61b2bbe1a52520c24f2a6d0a9e15a82a71ab128fe0ca829a947b159c51dc561176928e602e821d043e01144654a3796f62cca51ac4cf021928ce31687349463202c8d9499ba3aa43cc4cd49d98b7216dc59a4187830e2762015c749005528be2d58b56945b17dc300947d04f928ae073813b0a5928a62fb86030e691676235859d090d23b6476910291c3122c25888e12689289e7468edb104a3b92512c4350059287e2b693f4904b19e4054848b104a4fe250ec765005a039c0df49658c2a1d5c0f881888eb7122c9cd88e109611906320875a90db0964436917c90470dc450487f10ffa41521ebc2c129de49ac22586250af20334179884f0cb250044b282d307ae1f5c411969b0db52866120944c942b51eca264a11879a505a504c75706e1281e3ab9192940b08f411984b7089a06fa496c39d06a52436496890c93e30ce44f849ff928a120a107c043221e083a141c283002a0074012906311ed27f640d833921d20fd41e68179002a08cc8c6920493f708f48de49f7865e5b0a4cfc38520c5083e107899e93e3523c1a281c093df113416449e7888e12124f1d15f2bee26ba4f0c25b2182447c4d749df89fa4f424abc23b12ad276e4d782c88c1b4fac3e7860c93b312fc2a9460d8c1a4faa4e8c2b3055a3a3a4e5c625134d1836306916c938f086486649c5811247c24e1c615107a015c09f49c1819a24ca4dfd1a501da03ac43684b693731a2c240494b8c3e188cab88efe878f0f1c3cd894a936b14b40868af6936713bc74249b1a1ba08024d7c645046921b60b0886c935b08ec11f852c82ab065c0aa495f8ffa1fcc3c1479f8f361e7c3304125824a257a4d5c68d11bd23d647a930a93531e6c1e349a58fee26924d3c35d0d55269634687568f431e84a8549a18d4e525a4cfc043041201824cdc06b087126562318888932715c42984991a9e62baa4c5c75701c9261e3fb83b706e1261617982f500d20e52008d5ef002258324c1c069053d1efe00e87be9303042cb544395832a0a7a064c3950192244a4bfc0e5032a1d5c14f497989f2109a4bbc42709fa45aa0ddc39d0375259633e895f8f3618523dfc0130f7d1d5691387550c2916fe2df85ab0b5a2b324abc23f0a5d252e3cf8614929312a455e4935820a0002496d12b1a3e066c69544c78f32131a249c609092524662cc93d8921b44ac6914903a53a4f6247ed6a1090923ee47d84f909f63dc247dcf6d09fa3e3a46dc4f71c7d231e27e84fb1fc513be27984f509de3fa23abc7570ea618521dcc2e3080e0b4c1dc87650155229656889e691071e6443ec8d90b49219634380e490a70b5430a4851a0763f92427c2db05e520a63408614904f0ee405b941690470b8c20387cf0d421aa43e3c23f0c2912563e387cf01c906ee119823d092a06ea40fc6c70f7a40fc16f4803835206bc055480187364faa3ffc3ed07de08cc90e47c9878a1e7c3e447d98fb23e323fdce1f032e3c8a3fac0af01b11f6e02e881511661f6a3f3c631280109263258248825304a435547d9833a065c740436b83e20dac1ae86148f93017413d8a148f8b033c1c347bf803e235a3dcc61b11da24f23d4c2390466086a3c9c10b055a1c3a0e9c0b103a649623bfc199118e43ac000477b952a12a4547468b81621a2c89b891f08d51d8611996c08e97042c96141d3816206d4105806d03a504a63a481288e2f1f2411d470f80b200d40408831107621fc46982890bce24f2383cebd09163aea0d5c1b70356090237bc62500ba194440e86dd0ded1bf612e81188df31b7402e86530c4a1b7c37bc1bd0c291656098802c8a87244c48788ff120a150c2a287e7044e1652372c78f0fb114fe3cc853e8d1323642d1460d8f8e08622cfc7990b3d17be3f887fd0dc117ae99682708bd31edc3da902c8bb3188498145d785da17a42eb45a18c3a188474342ed821200e417685a08baf0424053935b0b41175636c892c8b67)) (q (ReplayFast.packedGroup 6 0x4e601f91a8826b04d409c44278cea109c27d8978902724a447947e38a5a14c409d85c109a518b6316835d0f821aaa343d4c929962bf42b18bbe8d071a0c343812f191d15062a08eea8f07205c51d46fd8d0621922ccd0cd102e1f0410c44cd8b321332229c4a108a6127a35fceaf1ece3e24a898e38872b08841ca4541a6ce3f52294c579292e033442791f302510e463a7881b07225b0c29487830dea259a167c2cf155514a63a7835c8a07204c3ee43e7a7060f9c13844ddad7a4a72249cdf903e639fa235d1bb226e1f8a1d0c6010bf2124a033c44d00cd0c562c190912cf24e42033c44b00cd0246537898f0121021e3db81f9010d095617b94968123033446b949680cf0334107825500ce0e84a708091011257fc953825d0fe2181c51a8115062a43a42a089c316d253ac4c843a1a91e15e41078255088a019ca4b929d074249dc51a846b14f22994536837f14fd0e8632a865f10364b2411982f705ea0e840f7446b841e28d4416916f0a810fa61e6913687cf00e401e8daa84ab0e6c12a42cf895e2ee212ac44b088a0f9c02e8067041e0954022834306520cfc1c28487090a11340f78999146a14a49c49497128a03fc549884b059e057499b8ef91db63bec7468ef31d2e1b64172863d00be4e3427295d884ab033422283e700ba019c107838507d2463c023832704fa14a42fc94972212529c35f825d0dfa58d412a8a8309b90fa61f3838508d60cac22680cd088a0174033820f191e07bc4cc8485146a0fa407f8091254e1bf4b1a8a93128a03ac09e82cf14be04345b68b8505fa2ee21f4c485090e0c2c066820f131e525c93b850306465a3cb3c83e9102e26d40868497172a4b145de4a35841e1114647910d150e140c0488a928a0711145379497253a297a235c06706aa0334222820f191e2664242850314de525c94e8a3503ca11aa281c05d0122442435f825d0dfa2a4cb1a936f09ba03ac2814a93907a1bf2547c7fd0ff21c044304a8381d629262438a5f11f914a69538a6f131e182c524920487cf112c541833b064a0ce4033820f292e0e141e683e7019a4c040488445041e1afc37e963504c2113407586bf0c0e323c26e883d150e5a7c2944a879e02061c8864a85895e2a92541d2a7150524662428919090d2a0e537820f070a0f340668a35991e07bcb7f49998c06266226fc23905e9054e26f903080cf054c1cd95ff041e0e6c0668067103607bc1d582208bf717ec3554067819a083ca4b806705e50b3e7ea8f2d1bda0b3c78a415382a64a9451a4a7b9fc64cdc77b4a7794ee2cc253cceeb2d063f520a9c15328fe28d2033d5dd14de284494994170ffe0b840334a7796d617f45ae4a75ac5e120a539ca7305fa0c0455b4a7395b20bec5e74a43969a12ac54a415382a6290a538cfd5266e3baa536ca9d16e212bc54e415394de0e141079293019a4fac5378a11102e054cb474a65895e531a530c861094929463de82f6949352dc46b4a43870a083ca4b80cd00220bd41ed88172469054e40b8a6f1492054a51ac20f27d5278606682f48b7b091c0a485bd0c0917de3d1819480cf083c88a915106ae17dc300860300ce1aaa4c7c01722a925f6b4c8bc692df19c452146a989aa28d22d8c11513c1019e354806684a716c41294005915a0012463c4f5118d241e27c897c91ef03ac4834179870a05e23d5d2fd11ed1e7645687aa8f371e6c528448d84964352233c79d0919078e0f1846683c303cc0f04425902e10924aac80f12a924564c781730af122b648a8578905f025c047809b0af200b2351c6a30d3a05cc2bc86149047192c07247eb806a59a23dfc3fd242d1db640687ea8bbb2034a6e42238cf6088a29fc76d105d0dd602e88ac8507141c994420f82e629bc536820f02e6112c22286510cca11344e086dd0dbe57745378579131e1a9c2b280570506120c1ba82dd022a299c294ca65266e289a1bac44b089a1efc04f8045135a0dd4427838503dd0dd682785dc85070dd40b985790ca227044c786dd0dbe189422686650896159411d80570d4e29bc03a84732bf614fc539852925c652340938283045e455c0378753243e0f244b7437582e615e432889c1131e1b7436f8625089a1994222844b0476015c35380752472127c88e84212c82027c2398233047a04540228529243e0dd403783c9079a25ba107c1730ca2270436e86df2bba29bc2bc8823041e4a34538898e904705cc22584450ca2199422689c10dba189436f95dd14de15e41fa822f046208cc88e898f0aca015c12181f1104607bc83b82dd14e63c045328a61144d29ce239853f0db529c611d83570416081403046cb9e62400478e9023104a405214bd091052e1b2a537c015221d29b6946820f244129ae75993371ed5299e78094fb221926ce27589b289df299c277969294d300fc9ee4a679fc63f9c27d8e5894cb3cac7e68f0d1f8220947ea4a279d2e289c775484b90963f92531c81d22c90e2605a8388936713c44d9484b9d9e3c347ea884b1e5529864e193668a8315041b2459d8b3a121252fc48508d6170424343b586a60ed41ab478d86e21db43c64a09941209a41b6497989c625e47f04a5d9ae20acc7574a5b8882316252cc6dd0dbe19144b24a579d5e480c7b34a55847e1552529ceb324063daa09cc1390155294618d83c092ef4e7c91590a292b3) (q (ReplayFast.packedGroup 6 0x1e48708a4d104b539c40e954a85032a2455085fd153501e64e087c70cce194403c844113ca05cc4128a810d4a1a7c36e85790dbe429c4b289150d4e0fd4118824315322ad45598aa515462ab44058280904b458423b8a4f104a2a649b388fa93cb270436e9403079a0b6a47dcf67021635aa21bc73f143d03e607c843691b723ec71988db1c85275e53f8ab30d722a924eac03b26d5274e84b840e936707c411d8350933709441258a7c9323146c28c835692db3d9c9b38eae904b3aac7498eaf1d12209475649699eda4d9c75a47c78ab61d3e33383908e5b0c8c99396948e5710cc30a88df14a91b1e11d936e8d8b0d3c9a783568d0f0ac415b8d48897b1c8c25e954e8cbf117c2e9463fab360d4231dc5572b5e4d8222ac61b08a9151602795cc83cf007c0f3453d9ae2066471c437996022dac1bc8b9e82570e0c09582748a5309ac02480b10eca06d21c8c07905d2096c86081c307ea05fc3f9881d20c60bdc8f1949685d308cc8da4299886a01ca0d1ce891d5625b4758411193a6275c5988b6b16ba0216909848c80f3068c04280790e4e257cb5d81110c4a57fca3f881b2bde088454385288347021403c947f27d50216332807902e6021432882e90c6e45842279483083e2a6453f8ab306fe203c6ba81a3055a2ab414c8f0685d301e4042868f0b1a0a5eb45940328fe0f3453b4085810a01e40b995ff052d02161c882e9010a14f21c8c57905d214f403c8625072251fc40d8111129e269c543874d149a532229ec07927d6439c88695cb0b961cc420a8a4d19d614c2174c0790cca194436e86df1e024434ae58299149a18dc67589ad12290a6631282990f8e269214bca2722190216a4b89fd2de901e604289c100f218dc21e858d13aa2b9414b80ff05d21b14ae38d971dd63fd402d95ba85d32d9c31486370c7e2a54515853c852f2d9c54c82ff095e520c5ac9547019a524cb45925880f32704042844f083e190c03c826721c633ac3158117290619ac53f8ab1090a121caa3824f102216a425485e11552244c216846108be23fc556872b155e05dc2a284b3096a14b455540799382021403c95ff0b1a2d9c54c84af14e101e6042858d13aa29ac4e0829705d201e22c6ca4713220adc523457f819a1b8229fd2cd15f914f66cb8eeb204a568c78a42e9889e107c32692a705d22da45728b631532093c5b381770e7a12bc91d42e98a7a4a5c1bf8afd054f12bc53f4079810a0a9c5b38ae516d20ba4314843d0c7e28ac6cb8eeb204a3fd478a80792b450ba65b38ae516c605dc407824f0e7a113c20f8643034648eca7595c7095e06142188a9904ba266c06988f7005901e61538f831b2e3bac8128f1506fa01e430e858d04ed0a5e227842d2b8e29c2042c0850afe0a5c32f866505d21a1a14bc0850afe1d34b2490e30c6e099c32a87750e561bf424240858afe02144b494c9149a0a5c8f44395894a03e48ec42978e5a195403884390c9a414c8dd92670e9e0b4c29f8202810b15fc14b956301090a5e2bf865f0caa10d44f28269053226cc4d29091052e1b1c31d959b0f320e524f2ca4d157e18ee3968abc8aff18ec4f2863b0c0e572c8868f01149a2a544d284bf089e3c0421a8a2f022e034c2bf4a2f92fa0c04517463bab963c04328863b0c6e10f4526927b148918ee31d844e949b293c52694e28c77572c8868f01085a18ec87190e9002a297c40e8564950344a4abf463b885a05cc540863b0c992a068328a81149d2afe572856916c12af63a696488a7f05ac29f4ab78cea2bfc1bd8af09503569c33a8a8115fd0446393895f04d6044254ec2190c290a9e15393929337266c22741118d02044254ac62922dd2a4e90c8614950f1914b364a8186fe0dec54084ab160d1f1e36181730af21b7c3e386c30dbe19f4340835d0eb22612541d3270699079e00e81e708b115be1e692a7262114e629c856e80ff00d403f4a79806a00fc69947278c4e1dbc3ba8727134d0e5640d839494db08e417c4135826a0c8a4f2c6370c562792534c0e711d1270e4e1916c94cb1704b2c4a4994d2234c00693529477013c13e46c58d8a58d24e6c16b139928d60858f82945f2acc2b68a7e9457571c2579635153120b620a882c944f45b420a89c38c86113a29eceeb056a365a153c2a70a7926ce829950f0109269684390530aa2154c325950e93230ac46a54299987a0a64326829b0316583a29ec53d1a95263e40d94748983218424f43c387820f0c16984c092f316e42db8a2e92cf26cc27745fb8c1217ea416c5cb090d163e2c78a48841f3f5c99b8eec827720b4094c4a9095e2b0a088c6250caa04a204fd01d1e5e402422b8f5481233f549018eea811324a484e406791b2169a030c067041e010c04492c900ce083c0218061011304440484061841e266404f80610c4e1cd4952896680c3019c1078061013e181c222844d0896010c03a89670112033c06a802d01ce04ec08685b315ee2eec5dc8b3f16c22ed41bf955280c308e40878060813f019c4b3810f0112027c26a820f0c0e266464790e3088a11342258043019e00b4073813b145614ac313847508fe2944a1e8a8710964e04513496780ce083c0218090813f019c1078607089a112c021806522de045404f862701de28ac2bf48d78f32168a432c7fd134920b656c84ab17d919d6a7583791739) (ReplayFast.packedGroup 6 0x18fe318961b07da0fbc2fd86ab2bda08bc11887f10cfe15542d2915d0c7d17ae218863109fe040405c96fd0d1e15e49348a8d02d60cfc199947f24e207541f695ef0fce1fc411782310f9224e41b8849b13ae255c4be82ff1479150624d853a886310c42a083970ef51506218846f08fa18bc20a84ff054602e40f4904302022224886849b200e3bac2a08dec88631cb4b7e86c7086223a41cb835688635bf4396847709fe0a8c05c926924b623141cb8a43086225f424d85eb12da1d8ca6d48cb905e113a396c4ff090619fca8d896a8b87514c257894883ab07544ca4541814e170a27fc0b90af211cc23f84ff0c620aec162961b226a0fbc1f6885f0bf61f9c35587f1045e08c4119921906e602f413c85411e02126c4c845418eaa1cb42a08b2d06a115063aa872d0a1e0d4227fc47908e60a8c05c88c5072e49c41ab83ed0fe208c4218910d22b23c02218c49b0a8107562188aa08173075431880b9102e51fca8d827d07e60e141938013002a08cca60941720ea13fa05cc1d50c621f9c05c88cb2bde09f400989d3070a0a7c27fc4ff292d274e52194969197232c24d40b983aa18c44e980b922c21aac31b93b694870fbcb4e83ec817307543f386310172156c347839724e20fb43f895ef045e08c411987c90436255c15d837293a7075405c855b08e611fc9f589918fce18c43478579072e49c413c83ed0fe257bc11782330f9202f410d838712af275c56988e7041e17f457986b91721232e31896871189217e42f83ee918b0e5c938885f87da1fcc97b449baa4e531a153c99b2bc1083e2fe8ba683ab111c462838506ee126c10780610172156c46582a717d6531c0ea880d150a091c8d0817510bd232e93b8497044a439c2fb422596b62b941258224918b083cb0d93ea8937083c2bc849b070a1374a4b449b87de0fb41ab87f30466222453584a4844b203c112420faa360e5c93887f307da08bc1198441094a083c05c82a70276156c34794c70c4a25aca0092190bfa126a107c39707da08cc1a7830b045e111ca8d82a3017225b42f58ae10c4a25ac10d940124322b7446288e70f6a232c4c8820e91cf2e3c55a82ff1791232e38583cb1741231657f8ba706be2f2a3bdc415083256da2f5cfdb26ce3bc22e4cfd726ce3bb224dc4af154d10d611b823d13a50406080894e854f290c257877a84470bdc4278239228d075615394c68173095c0ea85830af25bf405c847f01ae0344b608729005a10d4b45862504464fac46f88170b92156205cc44703aa160cb7e82570af217ac94d8589043e410c82384832d82232c10e88c50cfe10d424d80b88bd717449f545c3807217aa10dd5ef0bf600120eac8e702d215c412b847d08fe086c96d81d512ae170c2fd48c5a2ba17ec40b88c495c33e4c9b38ebe9197232c10e4adf8d0225aa24dc49b09492b7659b8baf16892b5633f896a92af095c4ab4ad3966e0bfc5a24957843607540ed84d28b8704042e1881712ad2b4608581091a591d463a887010ab21fbcabe4acf9d5e4cdc7b342298d0208a49044acd8336067469b4ac780624d2427e90eb293d266e127899a85df0bbcaac4ac5851a41920c4c6030ea60622561c60b0f7a0bd247dca5711f63e220fdc2af03f52b068b78a4c89cb35ec6b584e51ae5228645081c2957f43948ca82f88d9310bc364849e9353408c6f68fab135207e49da49598c06256255ec20d10c22222274ce7f207213a48174ab7826616ca4d4d023204e138480d42f18f3a0bc411c89a892af255c2694017802e0c8a51cc25714712a8610684a4953737bc77685f31e5d2656016820d132925764ae8a97914a0bfc5914941a65609ca454c09b0132018242fc9471282217c45481a12632542254ac79d06422a2253ec50d2651295608581091a4d13fe17884ff05e50a063f2828092bb257452a8b0492bb15b45e64437886e29f22fbca9312ba17da549c2ad054a3522546d5570a6110de54b8437151928de03d90b093b3276451b44c58f3a1314544c60b05e129b62d68bf294d710c42168463139a160a52fcdef020a366252ac5610ada2c0a3b3c80f0ecd170e3c185c303fd293e01a803f1a5d291e00587ea840f081c5154a45820a3702517c2f30f3a0bc43fe87f90c1604c4ac349398c160bd235bc80f10162044601420d81ea24e2034c069094904063f9810083ff1fc40ff4207841a081c05545f79aaa4cdc69e44578bee1adc901845693a702f439445f79d7e4e047c941538bee0a72011c23f2291006e011801b02a613dc4e941538036054c7f345c98b922312011d6db00463fa426c90328f3701743cd83bf0f7a29b23b6c76d121528ae009962c944f4d9c7a444579e523d147e484571fa527f601d8dba93a713847ee469593a61a524f2c01d282d23ee7b384e51f01094e1298cbe904b04148404375902a0dd4370407994c601e21ffc0b507fd1f1e0de8a928d8f005ca5a465f890e197c24242418352090492c46bd956e539a33ac5190d8d17be54584ab167901e6332807881f3062c07c458f95fe2b6ca2b8afa86f334e427e8da4852f362c0828de280f3199c2c786df0d1e01e43e3940307ea095c14b947f079a293419683f70cea0de456d85fd15e5163e03c86670cba17bc47d882502e615e4526827d002a500c40e947f065a0d1c370907b10b61af42c748fb8bde)))) (q (q (ReplayFast.packedGroup 6 0x15f459f83210b5216ac4148b4311665962190c581168e15dc5a0873d101e156c0b98a8b04a2578448989430ab648e43338651088211343b5842106ee0a7403c423b8d8205cc5458251047619943338b470dca1114a4d849f08a2117c2308b430d8205cc54582511376199433386510cba2d1c30a86e5012a11145508313094a10845a095590ac20c84af08b3b135a243a372c80f089e0e442168377168215846ff423b8d8205cc4dd85a9082e588c92c928d03824794328805720a258e432e92bb08c2185440a823b0dc918460b985ef0c2205cc2f78a8b0cce110421081b08c23199c3608b3111c62d0430895fd2ba62d1c59b8b39101e15b4a9f48e3966205cc5458665168e203c471482d8cca2d1a364c6c101fe588c94680d90832113c3328667083e10b45a38b31146e2d0220bc5a90d8226ec416845f0906497c36484170f3120b65a192bb0b561a9c4168b3e93c71acc59b49d3968a05cc54549d1813247b44de49c38132018408d49bf813226f603081168db7146c36d497982e602644be897904b126b648291e6928318844a049ab8ce223ca4b9c87f12e50c0e31e805f0605070e31e81c28f933dac759936705460e4215ed0870aaa1f2499e41bf857a043209bd143229204dc0df476585760b1c03c460b85d6074a166c03325d509ae135876505be0b7430582cc93530b1431b89a902e6015a4d4c2c50c6e015c16295cd002a505c193863128022b8caee916123a9266e2e8821e80d34cf403482a0932f4a0ca84420d8472083222cc45904912646a72811301de09824bcc56d1e15255e3f896a28927255c6d7849292af392c6ed81f51f6d0c0e9e482e50605252e23e847b0fc1223673880908cef009418c94168a7f19dcaf7850484b302640b9853e83870b9402f888c81db135c27690208133026412c80ed0732070a436ca931751070e93a81c281db02642c08399129609640b9811b24ea03ac076860710d9252e12c839d13ea26fa414c5b90b6e2d22411d51f06ad07164a581c48ef757dc8af82348ab3237c2ac47558c324d92114c229280118b63fb87ef0c591d4631090ba8e570f4490746fb8b762daa106c23d027e083237bc80b0bc917de40e80570afd14be4cd93f2898f00ec68f44bd804a12fc3aa4437956653645e34427885a130202bc39700ad072617b80f703910d9e5528ab32a2e29fa02bc39b00ad090e179949680af090c02b882884870e64121805705030f6c0734243a7d6015e066805683930f0c427405780ae194436f823b1229015e353805683632cdc17d8b30821b06c4030405780ae03a61cc806080af0e6436e86df0ca218942bc80e906720cec192810d048655040e4869f122a237c25e84c700ae174c2138281088244341b3428195ee174cb1e8b6113a216fc0eb807b0b76255a086c0e90ca20a04220838506760ce436e86df20a6245402b89ad021a01bc1b3c7e516c10a060748651089e0e14140833b0dba1b7c1bb81c9079a245402b884f0ab61a3c2c1852f0b5211cc2e0849f086e29da140c6dd0dbe0e1419c829f227e072458d882281d31b7436f86250af203a414084410d3e487c118872a8503194436f86dd01d2113c2b8891503e21d42121c625298a0d9c30a872b0882090a074c6510dbe03a422086fb0dba245434f83850392487c02b8245045e08cc37b828108ee2c6cb1c843885031a3c2fb8f01050117de48a83770d1e573419f8013135a043421c806f2336520c2df8acb0ef62a42074d53b0ca21bec48a869f089e1b7436f8385243e015cb47822f04661bdc88e85830ab60ddc3478a7712f20cfc28d90c70bee259c2f782fb01d22aa24bcc68f0a5e16a42e08437886e0bec4b3cb8f166e17f45c04437955203a421b46fb92ce1b7c36e83670ca20e1490f86fb150e08bc37b941692cf0e1489f43678d020d741b38a8682f72aac5458aa5156a05ec559495797a22fdc9568be082f745cc53f40e9954a2a8c55a8aaf155a0f8c0bd80e8929353d45dc48298b324faa411c33b079a0e1402a884f053e007400f94171271139e7c08f6714ae139c71c481f82761c2c2e148198b82498a343c68714b91f263fe82f48503520c14047a3832a0a82323c29b0c8e1e8c41147518b06015c3a8477b8ef6203c4cb477b957217f455d4741820a36b2386cad114bd1956386844e886b5a341ab40778af6195403b4083886a154a006c839001a020a015c65b00551a1608a89e2899709ac26542258f66089231fc55b12cd18364568a508b2b0f449cb42ef8d0a0bba136c26d0b2917ae13588288b1315e40b98a0c8a97202c3a04541900e55ba1ebc3d70c1913fe009854a89a31ff44d5402b903200aa265c81f29d90dae136836a884722b4211443189e6389a112c6191379076630f81d883af25e49da410186360f0a073c0b908620184073847d1385039e21880b900c20e4411284150c5e11e423786370202039c886948315322a2c55585b91435039e10f90430b12095c88580e71112075c2fd84d1065244342a04225817210c403089c2843b2cc41128b6883af44e410e81d7282d10c605c84ff08625bf42f5841508fa11bc1cb88c507de51fc31f87ef0bf627cca8c84cb093626a2396c4a3093517ae21884ff017217ac1cb86312c360fb431f85fb0fce1aacaf6822f148619fc2d284cb00362aac5dc82ff1709) (ReplayFast.packedGroup 6 0x4a4457183d5013608bc11c8f4103f23d7c2398f5902321cb21e8d293021a0f0c0b982bb008d0f0eae68545002a28441a8410d821a0b148b083bd022e04340dcc97b00ad052e1728f20821b04346b3833f067238bc7a0931f1b9a06e47a484471eba07cc01881991eb2041c9d088451082215441995b1029506e619f8e2f06723d0498f8dcd03e63d840868d670c3624f4469884927423d620d5c61b0d29053e0d58a6e821b0b0c7b0826700c204340c781b91c5e3d74046844b06723d647a48f410db2186c279803f2762053c8b48f4f03e6047c4728dcc877b22a4225805687133d3c4a28f2085b74a7424d424982e6111c02b4011819a0924a4b8adf05ea004411990cf27d5092656f809900c2045c8b092412bde0b6c124880114990b6e06691c904ba292a142c09901aa26f2124c09915ca03345b3868f01aa11dc04d858b0df6091c3098b5e843b4bbcb7a80e6832b033440b910b01364a9454c828504920f44a60879707e6483c0f88363032a08bc351913b13522d9c257839b04390a169528817019a0a1416d83d12d1e2682142c0cd05e62682124c6a7019a2a641de949705ea1a04a3b82df003a0e2412482850f062d9438643bd902e08e411983f308b212521d9c78b07965aba1d1c40f127a131a187c55b2aea01ba178d361047712f4512409f813e3eb2113ca09053e01e2111c2c50ec9087e01c93332959083e2ab85530fe21fdc2d2830e836306c404d42078ff6357a0d8c20f179505de10f84930135022e40a86270f821a7436e87171539014e0b985f6808f011c066884e808f18c4045804700a605dc19c832d07aa01e43f382f082ef022c029804f008e18c445681b100f205dc3cd835128021c843de822282ef022c13c8053008e06c403c804f0c620e440bb8207066a0c6c3ce9401077a140c05c4207915a081c18d87bd0f3a1a04a0082850b96263446f8582840f1e6c1a887d1280106c6318832713521e6a0bbc4b722be486c306408b8c6222b4ae68a9505a605dc3fe87f30ff21ef40d882ef0e420c6c1ea87dd0e022b8c16283c303ca172c11b8351277a081c04584ff223d05de3188a952b9a1eac17b81dd0cee08f457187e702ee0d1409f8227122a1b7c11f42278f5618c454a867703ba573457186530fcd05de3188a950d021eac0ee8ae30df21f9a080c631115a4584025822702ee59ec34080b10f2e0f5408092a52c6211fc265823a82030a3c14881010c29089e02591610c6206c4a49822702e658c423f82bb0477213c3d582f707a61d82113c63122c217eca0082bb0f3906c6361894e82ef4a9423f80cd0096524c17a89392c6208cc1ef96c081eb11241c8409b82ee026c56d83b3082e026c56d81b10746089c07a924f168106c620b809b15b606c411d881d01ea2d040c18573086624542bf422781362b6c04c82271515105e04d857d15b503d62b080f482ef2cfc04d8adb01322a2c0bb8227847612bc5a2417781362b6c04c8a8b04a203d42ad85670aba2d1c5a084a70306595420f8b3d01c205dc5a488292ace1ac43328b4482ef026c56d874d175903d607a8b45013636cc56d40f581ea026c89e8ada81eb05dc59c809b15b6026454586d101ea2d043ac822729a22b4a113c09b15b60264a6640f581ea2d1c39e809b15b60264368849702ee2ce45a4809b15b6026454582512756243c40882e10fda105c59d4177969203d45a3809b15b6026454582512756244c4a191af06f62cc45cb8b3f044e05da20bc9e325fd089e1e4809b15b6026454582512b021e2c1e68b3a82ef026c56d809915160944a7f837725dd03d604d93af15b5026e113842f02ee2d1404d8a8b095e10ec113817701362a2c3f68ad28137089c4dd809b01ea105c5a3825d072e538435c87f1167247b447b80d3070d105e334822782ee06c624b81b104ba03bc4e140f582ee2d1421080cd09522cf407a80f120a24aea0bbc82d047605cc54584211692202c12780cd0ada089c5a081770e7a1794489890f11fe509c20f841716621fa41bb837d167252a43f682e104662cdc59d92ff0d76129459e44178ada01ec1bf9554847705cc06689bb047617bc20c80f5247226543638416844f10845a482270eb22ce43e68b3f08a2105411d4451844e1d6421dc6b91671089e0b980cd103a0394113823b0bde106407a911308c6036420b4227819a2074072878502e62a2c11386671661089e2108b49101615b412785e5121e241403d837f2a52555459c822708a255e425d84b3087511462108b49049e2cfcac0838507920fba21dcb43257646e2217c669168d1086210951b166110869528a8b08420c045a24421a54a10bc210882c885f2a2c06684af0bde2d1407a823b082e111c3644421a54a2a2c40b952925022ce20d8cb37166206c417e89d283432b4c33381b0833f19a4084c061072103d607a845f168611844dd810904762d1440884af15160264b1a967715b6107c2178b41049e158c0bb85e11226150c42e88ff096612d4a138b3f168e1c6c2bd852d028206840cf837700ea0c863348390821311b42388447082a2cfc1908099151612bc5a28665168e159c0848df88643105459f8adb0ad237e421e963502122a2a07ac58b1112127c54580f5095e2d14216823b1682105420c843b087e2cfc06c855d290908ee0b985ef0d8226ec3088adb0476)) (q (ReplayFast.packedGroup 6 0x17c70d82c105760afc69d8e131c8609ec7418441088e399472f805b0299017e15182ef088e10f4140844b1d06399446e8d3b04f6017c41d8e43058a384c085803301010bbe72f82ef1cca017c17c883110e60c5c69d82c70d6a384a18bc2a3006a042c04042f98c7a017c151882110fe4fe478b8e6d05c625149e48e2285df11142208d3b1d0609ec1cb8e4284f70ddc03a855b033a070413d428188de10f473693f91cc909ee13d8e131cee0a8c03a810b14fe43f408b862308fa397a13dce7700ea0aec70d80cd021629fc08b967f25322bbc1728e2283c71e242d68a30828b2354410805b0916051421441b5847a0dc44c1415382d2147428d9259016612040da86a50d4e14240f180ad1636012483787f50af2015c226807904f6199c36e86510dbe0f1c0a9427b80f2199c36e86510dbe0dac14f41b582d2147428d9259016612040da857b0232147c14041b58af605a428e851b24b202cc24080490d8e046428481e30a3e156c2bc80bf02820aa40ea80e70792126c0da420f8e5215620dac09b0d6e54549608bc482a70bd40a9801d00da06d205cc20f24b202cc024827b02321b1c0b6834b0a3a146c05c848084f70cfc107834506960ccc18b853505de19a419f820f068a0d2c19983170a6a0bbc333827a856b46541b7427b867e083c1a2834b06660c5c29a83bd24b202cc13d80e7090109ee19f820f068a0d2c19983170a6a0bbc13d83bd24b2563c23f82b485df44441c842b5816602b487f857921c20ad41e180cd05760be4177838989360e241e8c3ed0e3e0fba1e1ca8f2c450ef620a83168713257429d4317841e4964a3d825b067e0d141f6420f868a0cfc89a406b805a01ac3949489041d0bbea47807885d712b45d242b592be5aec34687490e021982154c7f30ffa1b744e542a5893e0bbc25042638efa1dc44e54241839e07345d141f98c3e1c520f9cf871ba63d8c7c48e3921263e020dfc24b0b761584a9b4189862e062205cc62514760d1433386690171032e852887b108e21cc46a80390ce2029c22d91d101961614a0f41b78cce06c60d8839114c601820d8c6a70ca205cc33286df0dba18942bc805712f6112c21e84150d3e11e4237847d122a256411f81b11256520c2df8a1b153106c646f8550835f418c4f28a8682ab4b5cb2d95bf2d160f340d8414f856a05520a5c1f3013502de315971b231901963108033056a09d2021c043029e3d32021c0431e06052c6b38059016e3a9c15480331eb201947a481af010220c4419882110ea4fe47a7846f08e23d84a7c8dcc835f052c0fc8d66829f010c781814b1ace016405b8ea705523d6421e8f49029b188c3a5414b80ca112c7a4406580863c0c05b8ea7054a4d9a021c0b71d4e010c6e6803900ca359c159814b10f609c20a5c0431b9a01946b38105016e3a9c1598839029602ac7a6414b829610f47a4414b80ca359c05b86ed1d4d02ae02d961880cb019422581af1e910196160844500c219148d3811505c6112c7a480650086373413480b71d4e0ac479e83bd036e3d84aca88c920ce528479082eb01563d3404a8f59253a236436693d91e9d010e13480b71d4e052c6b382c108960194454806100863d240c7844d0c463d740d782b11e7a06fc0a78e2f005a13cc08f814d03d24a320d7c0b726ce3a9a0a5c0b71d4e0acc0a58f4d00b606bc7b0847d144d06be05b8ea7056618740fc90ba829702dc75382b3087a289a08cc1af01320902086c847215902de08c80b70c6e3d2205bc26302963734a478d67016e3d840868f3d020a0adca984263a91e359c08c814b1b9a02dc7b0800b1eb218dc22a8f488233199c08680cd291e0aec78181192cfe596c04c8d670296043479e8909032e2bbc12e83cd05ca2644790411982963734a478d67020a00bc15d8f03019a02dc7b0810d1e7a2ac436c8263068a242403e8119106220d425b906710860bdc969939f0711098eb7a83f725de275a0a5c14b03870aec871414b84c6242478181c3021a3cf4066967f0296065c4548d6682970264577856f0295098e0e1810d2cb5087630d96cc8387070c086968a838743fc086948f1ace070c4848f41078607e60858f58838704340a08351016e3d840e190ff291e359c02580d901663d3c1fe8f2104c6033404d9493079a0f6c47381f90db23d620fccab1174a042c90a41f585ca2e2a0e1c9c1016f02dc6e69161038611f411141c383ea070c086821c83eb0434b2d81c3816e37348b082a3021a3cf448481f51ace0ae40808f0325323c8417281f915de066c7ae84771e9e19e405481c308863d320fcc0b71b9a45840fa809d1acd07d605b8dcd03ea11f47a441f59212043479e8197016e373423f8f5f22c20a8c27c80311492241a05bc1f903ea043405b821c87871ba4a3f968b297102de0fa80cd03f202dc790810d1e7a0d14484948f1ace041408c84b705ea2a8c1ed825b05ca57bc3bd8f0283f322a484d41f582e6043479e8a63280624240fc8119820a4c8205bc10d0786046405080b70da20a8c0fa81f9a91e359a0fac02f020a031c4208899061102de3189401016e24241ef87d7013607d47af40b7823202dc318940115c6482408683c30176009413c835103f2172c2e883d1013205b20fcc10d1e8218c4a008f5f03f20f7404d43d18e5a3d6208cc0bf0c624a4ca0b83d12802) (q (ReplayFast.packedGroup 6 0x11c4628388840f026c125820715f62bf45808a7f0f1212bc31c42079a420e2c48683e726ce21ec1038847014a50ac25c8d8886ab0a8c4e88579093e113c163809706a3020c24d8f0101210ce61aa805306a10a9694e894505490c0e360929d0729090e02c824284b313dc0014201857645ba09fd2fb0c0a25340a088bb08020d4a075c33901d5043e334863681d7012c133883d08560cb4181863708f608e411e813f09660f2408780eb046602fcadf920b29c25a2c1e688050fe21fbc238878d0b4a4aec100842f1f09080604d840901e202640b980bf04b210545d5910d02921404100886711f10c0e133804b107a10ac11c823d065a04fc1e4810f01e208cc05f90e305760db4adf920b29c25a2c2b783cd100a0a8c15d80ff086610bc71c8d711ece3c14792877f06063e0c2208f72885f026c04c8173049610ec0e6842f15fa2c042dd91c0885f026c56692c10bbe10bc0a6443b95e62e441be8ba68867026c0b98259048e25e4960842f029a2eac2f08149136110be04d84bf09864abc95d8863174510ae1a2823300a60fb21fed43f05150036310800c86c31cfc3b3434183d24922193c4470fc908b649a81eb97f212e2055c105055a0c9ca1f80aa827304140858df0814713f401f83f90dce04841fe912313be04e43d687a71192233c12381eb023a24dca5e94bf260a05d41d8873f117e230445e88ab045a24841b080a30cde0a1a193c05b0c7a0ab49e441b9924e12c2074c10b1561014e074843d068210ac029833903721f6c31582c5064e099c8708487085e216c499442faa7623f2215c2c50c5603a4321839b0cd503a631582c521c203a2210c6730355014e20a8052882f10ac6ed43bf9b0636943d98da281d325ec029842101d1090e156953081d30efc162862b22de572407481b9090a44dc08b8242877f105c0dc8339064e12141fb83be885737f43d98dfa884303a42104417858a105c00a90e8882f08e431582c501d206e420b86030c12167425286c10cd610863c0844e882f18ac11c826714c206e424282c50b3a1a0c19c854880bf017c2e384fb09c640c2207c6b70bc5101627788c70c7e13e481c42c38f6618644db428187fa17c43aa40e9858603a20dcc281072e26fc0dc43fd8c321c548cf912287ef44dc4a281e512050b463d986190ce6229c4929067023a1b9c16841ab8db206aa1f9c4a929f9021e02d808687bb18543c7835d0fbd003601e85d92106003443d43d7832e58921eac03526690f1e04c85288277199c09d40f5868203d21e1c26914b10ef645483d687470a8c56043638eee19d2188c05d0f8d031640580c4860f22b456142f99b6a4d9c6e741cf8b7620440e7878913d21b648f742e7839a20241f285fd210a1b6417388c285df198c2c3427b970e54220d8c8a921a606c2111c47f13a10876b3d93068407146ca3d41b1a5322742077c0ef0c19053604d88290b762ef209dc447036102de2e687a880ff170c2db813a80bf171c274401186a6080c99340038006053469d8011056e390c1778e1305460ab405b8e1a8023053469d821d1cbe0044743861b00be36c4082822280bf053469d82ef1c2601fc10e8e5f00223a1c30d840f11a620ec871814d1a760bbc709805f1d0601fc15d82c504f50bbe10e86ed1cbd09ee70d93351c8501fe10e8e5f006a09ea02fc44100223a1c10e8e5f1cee186c732814d1a7600d449e805b1192234c4668821107624a436c810b03561a5c040807f00be17b415b8487085616a4478405f80223a1c10e8e5f0c36053469d805b25860a8c871839f1c25004610e8e5f0022384c9b380111c260acc13d40118022017c140c39722c1017e10e8011029a045c02b40118006017ca3f8010843b0be4140821d029a34ec21e8e6500b639dc085897b1c2600cc28980810bce20c441082ee85f30a0410e843d1cca39dc0a68d3b0c52000c743810b0db20be470982c52aca2a7a17cc05b0b42144a177c42909160bba140c4471d06053469d8e43033a070473b80030502045c23e8e870db22bf2140ce77029a34ec08584471d06390c0ce81c114fd08760a68d3b043a0acc709421d854618da043c0a7005e041c0a294e88007053469d80871cbe0a0417c8e87043a36c40a68d3b020a021c72f861b0006088e52392c28007021c111814d1a76397c15682b71c36390c32283391c9e08746d882f91d0e186c0a68d3b020a00bc36883a30d2a1fac46488d3119a17c4007811d1092227449480030d2e0f2c188830700860b8c1b1829a810f053469d821d1b62041401782f91d0e1b440438e1305661684af2887b10ee211c44d830505c6101449880c70cda388c05082dc862f016c1cf4087887a39dc0a68d3b1cca016c10e8db1020a00bc17c8e870da21d6c736846d1d0a021c18b8081106a210c49493a10b761a5a18bc2b720d108760a68d3b02e60c5c7368e770216087473296d72cc9087621e82f91d0e0c5c7368671029a34ec368821d1cbd0c5e18b8e13009618ac238822304f90c5e0a68d3b05660be42d0803304ea21dc4948e870da20c5c8518e6c862f0c5c2388e5e862f05343768d3a85f30be40a68d3b056e390c124c249036d0be60a68d3b02e6199c54c810b1ced0bbe2378e6c85031bb4709427b829a34ea097c265025e0e420a6c14d291e384a0a6c44b266e397a02fce770546) (ReplayFast.packedGroup 6 0xac5e38399070a2bf45cd807b0e7e05d4839415986ee442c5e4802b178e1c0c3858bb902d20e641c283d915fa2e6c19c807b02ea5a6418582dc821b0384b45809a81c3162406681e904aa038458d810d292e524cb18928d292e499c24d8687133e21b2086c1e9163636cc030881d019a19742bf8565027659ec02b84e30ca206bc1b591d905ea1d5c0da40e184aa04346d9881d01c229fc579953524ce2bd4255857f0d1e1a9c1d98b0081c3043440e80e1060615fa070c255021a05646d9881d019a03840f38aa703b62a941c2947f156a4bd42fe41e781c20dfc0f3881d019a092437041e79b66018454040e18496056440e802b15662e9c5d882fb00f603842558b8d03ce500c1fa8233237a0b2c46183db1795079e0e683e106ee13ec0ba8385173905e61c28b7e82b320742ad8450821b09540f4802b292e49dc5d2817915fa13fc12d80cd0ab6159c2b08bb9177e043428092f302c605643d589a520c612ec0f34501830611144ad8095030e1eaa086d0c1088a043227fc25b141e282c1cc83f5102e02145e4417984aa2ac40159277292e063c1bf806124ce2a0424d838502f113ee415940a89bb0e14a3f425582e62e940e6809915fa00ac5e3856d137e02fc9528bc907961b3a0bccb9b0d722f1a086c75924c100ae0bc82a3275e018440d82550af203341cd83f50466137427d865b0c9e41ec3538565233625940158647021913ee26e82550546525a26ec39b019a05e4151881b07ea08c41f784dd0442261c933443985660adc7014311862234cc1568e1484ab05e415193af00c243120bcc39b02f20a8c9d7806110365384332849b0d0d05e615193af00c24b241cd8179046609740668637231a01e412a410d854601e431b8a4c8017041c30e94ad217621ec005810c856b424421c8649056913e694980152b9913be81487b320550dae322862506d513b6223839089d305a403744e38cce0e44223807889c348fc4354303836e092418144cba91e0e42214c2a309963e342148081058e112c1b240819e0e0a8c6ba8059010220c441d887f11a63c5c1448f750bce10f449e8f6a81030204b0c80351baa11f47b5442989963e3415182bb05823acc6ba80330852020402d8f75087a1f22214c033106220cc41088751e3e09d47b585e7087a3dd47c1805b0852122c2378f7c89971b647c141b183624722263cdb30132205c8fb94f6898710549b844bf85624be225ec397059112d60da91bc8967112cb0b44b19566129e0ed8aa4893f00ccacc449782161d0224ac4650b3d124e0a984618d8e23a218bc61d05990a5e14b8dbf1a963b3c77c8edb020a537a14bd3671b163f9414b83171f81116e058928c88b311842604435806610d222ac86108c2262a0a7d01f1dde3e1c73a8fd9029e366a203c2e3080e1ef2202c2f513b50f8e136878c834f069c030429f947e192c14f89e51309096631f84ef080a096473f41db901e29fc2b6824f02ea0df41f189132bc216a40ed8ab52216026caaf85af15562abc3ca896283b757842d4873f275a12342d68aab01362abc0ed899c87c7203c2b692d8818b2a943ae89d70e7e29fc1be856d049e0f8c066951b156a4eb455584550fde2074558849b0daa29940628aae88ab29fc2b683f504ae026c2dd852e88a306dc2bf43df8eee06da1cfd13501350dd63d884ed10d10be608b8a8105f210f4223841506ea3abc759839f1d6d0dd61ba8d791aea35c41cfc6d915ae159c564437586ea3ddc02d90b886eb00cc30e839f04ea002c02d887b1ee604346e842f985f20cf41ba84410f920f7c9b38f6f1ece187436c90fd0ada2b5a1efcea91d6e186c523953086eb0dd47548eab29be3ada1bad3671ede3d9418bc61d062d0cf66b593671a7d04be334812e860711042238303089a01e2078c0f1138505de225841502ee0cf408b87790e060ddc1ba948315562acc3b48943122625521bac779073a443219ec09b07be0d0c4cd4177867a05dc3ea87c30f960dd44e3433d8d4e16620bbc415087a0cf43bc922d068605dc8869279125510d630e91ce87a70b241c840879f123dfc0438f7880bf0f4c02f95c300050f4e02f84e90006138473c42dd932e4aca0eec45f0909072e8119015206e175477b40d7839619a49b7862726e6072c06b82dd016251dc90d903f045e08e40ee8a69086a221c4e290fe85bb4dcca88426b854a26e20e5c62701620e442288777088e28a49b9936f0cd64ca4a3b82dd0de21bbc0938441253a1a2c48f957281af026405881cb275e4dcca3b809901ae43fc31383cd0869075e0eb85af0b7216ec5fa40d7a75e4dcca3b80b101ae09ac1e9903f06321cd431a834c88a31ddc9b78609207e51da224c30b0e06050419c44438b76092c90890dd2c29096627c825888770ae40234433959a551a217c7bd23910c4615b82ab1a6104963fb8124837b1b0c0de865d0ca2214c188442b8e421cbc30a441b88360152049c1c101262872200c57d17c90f9e4618705072b1cec44a438b8ada12344898943101a47aa1c4c4f109e6000a140c7b305010d5631287750ede195c1ae8719134d081e99e9087232901de3e8851908e6189c28685250a4213542d485c10b9a11fc4e88579040e1de43ba876f06ba01da103c1b727d60a8c4e8868f0c4e1c0c02b96ad17ca1a0433d8355088a081c19a8201068e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc26791cd24f60c8a0adc5c30ad62faa03fc4150cd204ac2bc8447009a02e403f818900d711ec238804d09d2082c0ad820501a201aa03fc12b082a252c23d86690cce0514223807e83130e5cadb407f97d6207c03f903882b327cc0ac417989a24d820acc32713b21b2a095c3d9082a11ec23e804d20de11c410481450896111c21e862900560f6c2bc82a30cce196433483970a0a075c0ac82bb093640ac7c290291b323bb481187630c3200cc0ce812a82b30b2436589f12219051621e8471092104467d7810d8f623eb2074c79f04c9038636c80e8800711f481680e11de2000c01e8fb108f611c4815933b201903862258d9d00a63e2415b80f1000600c40cb810d065a070c0218f1902420d6c088883101c1044643f811d26da4a1a086c0f100a611ec7d88003205607dc1cf40f180a602e41a2965a81c310f49a58ffa815723d4685408ba75e018201dd5612285002e71c803b1c66002c71f84470bb638f2005c03b1c66002c23d8da88017002c699803b02b1002e01d8e33011611bc72086d9020e00ec719800b1c0602fc4e886170c6d022e71b80a7097220fc01d8e33087a051471a400b807638cc159800b0c3a39042378e370bae122c21e8e3480170acc01d8e3305da38dc237800b1c8100ee055803b1c8205e4699808b0386040470a83112532042cabb870e811705e46998da9020e00ac15182bb1c2a03c4a82861f000500ee36c803b022234ca01dc08b1c8200ec6d4810b0dda090c70181c31c29022e0458e1d007636a40bc92991a66040421c810c8117022c055ce0302f234cc21c93668117022c0bc8d32811700d404584211c81022e01d8da922c204040e1866703ea385201dc1791a66041c01d80bf0812045c0708e03011638d40c48e1d0156390447682430912385448c82bb14b50626b4082e305ca385415d864c815708843538ab0811710240bc8d3301c2380c05f81170af2041c02d81951c82076c30f800301563874110808b156102ae0bc8d3308120384701805b032a39040ed861f000602fc08b8579020e5a0405588e105c6385471b8645057658bc0c4829a84431f9c0f3c6670055076e08381c9a58606f6151802a832b05e4699805b020e00ec05f84090d1e440c0d586eb090e232446685ed0b522084494930f11e21a5a0bcc11102b3112c719411180560a8ca47810da6ce380a03dc2a300f503c613386270cce0aec70a83471c620cd413c80cd1c4a03c4720862d039208a470e83c12c8d03c61638d3301e2042c71c40f1858e34cc15d8e150cd2199c1218e33088e12cc71c8e3d0db225f2070c6ed1c650326159810b21f900ae07880e10056206c06486d1019a04345ad96b5219e5b0c3568221292e2a64119825706160f241db82f5095e026c5ae82cb07590436070802b275e2b940ba80e100560e6ca3f96f5235a0f84070802b16d64ebc572824f0192204407896052592026c12e848d039a1bec1e58a99121e4714081882a81e303849d780610ab60e6c1c840e181c203c454c825101921b4493b880d292e0334086890b121e22ec088838509ba0b84b458b6b16ba29dc04d83e10f160f2c8e586d3039a495c39b88708223032407080f115320434485891312861b4493b8b5b0e7e044435e91ae8223032407080f115320434485890f0da249dc4068399227a4bbcb458b6b079a2d7453b86d325fd043607880c90da2038493b9497019a156c2b0856d0ace2d8c572810d16c103c606486d101c2525c1719277019a0c04078855b0ac215b42b38aad14fe2524086c1832556059428092a281e30c040788aa506f6076c8d78399227a251cb458ab5122e123404d40f192ea20341c284dd05c25a2c55a8aa72972026c0e6848d07e217f4367890f0e0a1c2436986d9021a4bfa070c0c90132097403080e107da0e44adf855b254e53cc07882fd171a0dfc5c789ed07920f641e6809b1702259c0e686cf0b760fc436c861907ce287a086c395118503c604c80c9254e53cc03080e10722156c12e83f50fe20fb41e495bf16d22d645b5824f07b20f3404d8b5d0716073437d85970f162d6c173890f0456495a070c09901924a9ca7980e104fe03c417e8b8d295605e2078d2a701c209fc04c80c929e62da4a55955081c3026406492a729e603845b4825d01e203245af83f31226250c2b68377235e5542070c0990192018412e80cd05fa014c4a98b83095221b2064c07b16ce199403d8b671b662b940648b5b02ea2da435e880f01c22dac885809b2abe2d8403d8b6728fe0f6c39881950fb5038603d8b671b662b945b480c916b61cfc35e87a52a76026c37d8a1e819301ec5b380c92a76026a064c07b019213745b540c983d201ec5b38db300c21e9417083850722156c088407b81c20f34015858901c201ec5e3810d17360564977961b226a2f24064809a82b300ac2c480e100f62f1c0868b9b02b22f240de83cf01360e64064c80f15fa5a6406441bd86160e642c480e100f600ac5e3810d17360dec4078afd2d3209ea0acc58901c201ec01594c10e56442419580e70b29043617080e080f720746d9817300f60564a9a407b903a05cc015807b15660bec1e6810d171901ee6d9817300f60b84253407b85f601ec0de82e1081a2dfa0dec81d02b30f34086d21f045e06f2070c0e1013654ec070809b021a0a14558815906ee) (ReplayFast.packedGroup 6 0x586c0158045009e199c164828d2cb6239c89a809b041601240a0910d029a0cdc1708591077e497420b40198326082c0ca80510092004c00c8817009a0394243821502d60cbc2e981dd0569039601582a3009e0114028804924f63c0414b404d80a2012422084870a360c542424019819a064c105802b008a013c0ca82c9051a199c02880490032005400983f529c208c411080e50eb225741e689cd05b2160c3a9828d0546198c4328455009a0a5a110c7f7065e0dc2105c9f70d59064e01586690442205c0098045009e00ac0ca82c90c8a0a8410583ed148608bc0098045009e00ac16486450542006400a89cd04460b540c9422385be18249b986c48417088440b880500260114027802b032a0b2432282a1254e09fc3338019002a05041e483cd2d16273404d820b029a092c8dd849b081e17fc48981cd11562bcc5c892bd174d08860098045009e00ac0ca82c90c8a0a8406683f504660bd43a1820b802a014402483a105bd0816328849883ef214481d8e5d09ea3faa0fac1f5008200e46ef41f593fa3b2a0edd48d14561a220e9c483090a04042e941cb9a7e4cdc6b5411b823621ba0d2c17325ae2f1a0cac397005503a6074928504c9064e90d82ee8313130425086f30dea08320c1c44b064104b609694ae82b3066c841403b8a6600ea003c2af033a1d8c1ad8381116222dc08e8839000e4cd2096c8d310760f52089d547086614f203bc7d106aa01dc9b84107ac3644d42e941018d4e1f5c3e8807f0446151c0734081810235d4080844b1ed5040620480811aea00ac15182c706c902060ac812d02263dac083807503063e34080916103864a643348f07212a1e4c0408b8d0eda2e2a0c1c12d020e438c0898f6b0c3604b415182bb1e0e28d4a824159825a041c33390e2825b044c7b58eb300ea16349b34113820e01d41c882a31f06042c21e8f7500b604b475990bb0c3a044a096c107022610f47ba807507220aec783863d00b6041c7c1810b0cce0a8c36c9425271a3c9c17181a52622038400192412cb9041e083812d1f19041e03a83910cce0a8c0838eb31baa05642378f8313a23df42eb84890935056603a87c9020f37547c18107025a3e3403a8391057627440238aa3212a546c110412d80ea0e443338f8313a2038208dc7390f0e1c1440388712975044e23e8f8c81eb442c363406d83ce064c3348193058208f4118811b03260b0434d806d030605640c481930cc60b04151869b00da060c07a811302b208f409683570396074c3eb9401032904b606681d308ea222409641d38a6209648868a5283970a8c17c41958d36060c11e8231046e0d4c066836905ea26ba0c9c69b00da056408441838576132a07ac06d03060aec07a418380da1a6c0ac81830642063616080608307189c8b782c100da1a6c0ac8183031310f40c48415221906266ba8eb31eea064c7c141838c4e45bc16082a300da1a6c089800b02b249d43e48acf067a042c0cc8a7e80db11340368179857600aa036c06d08820a9493a869b088e04b624d8ace80db05e4096806d0c8a19a414e41798c8a11040ac806d0d3608f41188237025a08d414e818d054649d422380cd094a160c24d84d514ad04b611e89e0822700ac09681590d3609a4151866705760b04334811300a210f493a817905f22a04066868f156229fc5598aa10ada060a0bcc11302b21a6c11e8231082a05e2089c2c10576199c151812d02b201b434d823d046209a40898049005a49d40bc84d514ae054e06696230935044e0a9866905820aec15181590d3608f41188113150229fc559856d06c9054e33482c10576199c15181590d3608f4118855b0882046c0a982f91502033453f8ab10d1e12940c1c5cf1551054e0a9817882fb1b641824179ad1629a20acc15903521a6c32291a7057608dc11882c10302276c0c18099047a033417a81d305c6199c3348a8115622ab45598561085105660ac869b0c8a469c15d823704620b040c089db0cce0a8c04c81c1088205e422382db11f505e632291a70d36056415d81830802133c49641598d3619148d382bb046e08c4160818113b605f40c18b9726b205641a4966682b3199c151809903821104223929d0936139a0a2c44b09d904f60208a4e807b00fc01e94f0825743ec57e40ef81d6046a076d391288901ae04e802a80bf027488f404da32a153c10340038c52013421e84470896000c0b9841508e211ec23e80cf01aa01fc03580ed0c0e0f6c02f40eda482026432c839713ea141407682bb01de01bc18785b302f22cb400840ef85760a8c0e583db03ad03b625e80eb252901ae001807f082a01744a5824d00bf111c314847b01aa033c238809902e6112c21e804d21c20e44647916f00d6017ca1e815880ff19a4015406b82e626648b780ee8007000c09596670055017e18993610ee6323a001c02b082a01fc09586690cce039c151844b088e10f423d894b00be01ac001813d1f56408c07687b500a6551c58f413d8cd24432035c43d088e112c09582a30cd2199c073807f00be15e405c80ed00d61182076cfab204a3bac112902680bf11ec238857900be02e40768fab204640947759007204e1ed46cb8671086903b623d804d00d62cb4076901d09b640aa02fc05f067101fe095841508f611c43338145088e10f403f83390b86017e02f813d2b36)) (q (ReplayFast.packedGroup 6 0x20c26481d280af19a4045402380ae008c2e5850f005211cc23f807701b615e40cf8109054601a40228071088a06dc4b5948f07420d42038c44508a501a603b8109004614940cf80db0b96143c23986250cce113c3559401129e57bc0738345059201c404683f50fe202dc251846900d200641f140b7889e01c43128655040e155411e821a811b01c4118823303ba4c5a03bc0230b96058c9d78db304b6019e04c857908e611fc4b593eb07420274450402388e6015c08080228053015c08084d500ee11cc011d68b0ba6008c0b08db32a5a096c2fd87ef005204dc03590d8805302642bc85a700ce023488f4023ad16174c515947b005202dc1f794e107ea0d140aa822f0466008c2d3867d0cce25aa011c8eb0b3618943a782c9129e269c10d87a30eb2008a05bd68b005228ac2e987f10fde1fcc05b8019165902de2d3849d00ce08dc02285550ca9027e3f783ee80ef08ac02b807700fe1f5c1e484d508e616a43479371005601ec5f280db221a39c4a939297094604ac473870b148101de02b84d502025bd4a01965b25de4dc4073401f8cce05dc06d86690cb215e403b825f02d611dc0c482092d5a17ec1549371013e04fc0b4929b01a202dc5f4852b1112069487884d3069a007c1638654834b06942a7823a827f036c32c816b0412027c334866726e217ecb56847704be18b42bc80770c4e1b1c12a8515027e5174213849b0cce189c06d857900ee18b412f816b0cb20824b56866926e2027c09f82550a2a05dc15192bb1f0a3f5c81185c91ce60cd49bb8f54827f2c6c2bc813f1032119c946865484ab036c32c816b0412027c334866726e2135431394012d5a062423b825f0af201dc151852b0696496419b84690936115a104c57904a9027e333844101b615e431396ad0bf6116424d866701b615e403b86270cb205ac23b86690506167ca00818904be082414e83352576027a14ec2a305374aec2e44209831205dc89a41898cce036c0b5847704be15e403b86590cd2189c15187d3068e5ab42fd8189050611042cf8459093617241ec92ba8313036c333834904be15e403b86690fa64dc429582a902d617ecb5683470c4e50041e484770cb205dc34782a30536025c22282c1011e06241048883098a126c47385c9133a4ae214dc66700f614ac5cb8659089e0a6c5808a7f04a20bfc2578aef256a164c2338afa853715e4333811309362224213813f0472134c4ce86c682d7097c33380db0af201dc32c80db0af205ac9db842a84bf199c06d85790cb219a426182558d4210aa0bbc17700ad09262fc86090cfe1302123c6b1102249fa120c07b28fe5a2c1e688e70136259c1d984ac836314643bb858280371354596801a82ef1de42238249098611f40bb405781b6015a0aad157072104be36c807a81b7036c0b98397254a200206dd2a50c4a22a40b995ef0552100caf6965b13a2034c067812f22da06c406d834704ba460c92087f1070e276a06dc2a902e657bc45486252bda04bc8b681b113a2033c069847d01aa596c23f80bf15aa09542ad83c902e6100caf788a901321a3c1e6825d23064a544e292410fe2036c441838713b60d140aa899312ce026c95d858f255e0f94123824109c1055604c817300f6026c0aa858f04be236c1be86d71731097e5ca838b177909560b995ef11520aa431295ed025e45b44e880cf01a611f423f8ad50b16100c04c825504ba460c93a924121961fc412f823b04b22bdc5d58112834b15c40c38415119501ee015807b010b5bf404d407b80560e5c0428ab1254e2e2c04c8afd049601ec01581a52cb656fc184856d1792225c24685bb023a244c4878911115622ec86d83cd174a0ec43a383f125be0b940a192bd28d102160428afd05360a72042c02b031e0214334897c810b02142dd8bc9054f546c0154085831e03fc0f4802b141e282c03f8bc7054e244c42e839728fe2f240428ba505c20af214ec07f00560e5c5e382b7178e2ee457e824f053a2ac4b2d95bf07922f243e6958117361e2c1708ba4853b2ee45e3829d15fa093c4a8891310ba0b6c15ec2bd17350b6e5dc8bc7053a2bf412789510056283c50596fd05c251fc04d8ba524262f2215bcbb90056026497791f715620f2440b8251179256043c582b6857b260435c42b7879a2e9214ec5b90b6e026c8858bc885372e5c01542999dda4e047eb42859dde4cdc7ec427b95aa1242133c46f092107fe02e88170fc21f743c881ff0c5e0f72132cf0105e24432088c1111f610956001844e849b009455b40879bae021c6bd424588c61212121c02d051e1eaa11ac5f1082508ae40e8450845300bc41241258fde04920c5c18b05310896456842e84470f7c39342218066288a020c041093d082e3338302840318ac10041df878644fa0e7c24b039d077615e8552832727bc015416b8bf657bc53a413f88be077c3078861157a299420e87992bde1202083c44d09c5039604084f300150136784828b1f7900660b08195008a013c01586670326082c00c82c9009a0f24347828d009205ac88683db26e247b421b88e7101e5a2c1e6809b029a259c125813f05d50136b2d961b01ce17ec0b5936e8033065400c83ef0fde0fb4117961b226a064c10580510092013422084870a36041c18a88fd0b4d01360b5819500320fbc3f8819307da08c41b8830b048a) (q (ReplayFast.packedGroup 6 0x596c3ff87f10462005c675820100a60dcc012c07b086e031425782ff15de1ae45bf401780a60fb41198231045e0fbc3f794d704021ffcb2d9135291e017419c801706320f1418d90ff004a323c16b8279005a01cc21e83a0804b18ac1778a2d0c29005ea6b820100a60fbc3f883ed04620dcc19c801704f24c9c18587f30ffe596c89a961b25de523c01283230bf6033cb18812b017e239c21b81530136110c9628b90819f033c2aa8f0101a1033e03d805d088204ac55080ce804b535c100805307de1fc41f6823106e60ce400b8279264e08cc3ff965b226a586c977948f0c560174012831d0d8e039c03d80eb088204ac53080cfaa4e033c0f989d7032e125a075c05d04ca034609588e7086e24341df81050189005e3158999002e09f2067cd811a6e052c69440bd808209da05bc7b3265d025624782f2811b1454994408b8332002a041c0fb111101de23d902280db00d40d5404d80560e5c313806d0af200ac220804d00d61c8c3908447003e020c03b815f0232197a03bc0830c4e01b42bc802b0882013403587230e421ddc045949b02ce01da045c0830c4e01b42bc802b0882013403587230e42111c00f84930cbd020e3bb862700da15e40158441009a01ac39186ef0dea4a7432c80830116004c04682a127220742046c08d0325022e37a857901150236313806d0af200ac220804d00d61bd404182790696022e106964e80d71164177404d888e00ac00f8667054601b42bc82a7009a1464391848709020bbc23296fd00d6126c14d404d854e00ac045866700da126c313877728f24dcc01583970cb2113404184470882007c151806d0af202341a483d9068e053c4b6804d029a03342e4836307d602540d88a0505ea1dea04ad3910ab208dc11e8404811b020c015844100da15e43bb862707da599c11885590b0501ae0599630809b01ac026408b811600ac00f8447011a121428c844d054e0e5c06b408d80561964220862722c61bd41f483f68117020c223802b0882007c1358486807b00f470240838de6141c3bb8627050600ac03685790106111c07a87252c860bba041c5070c4e1ddc14186f30056007c0368579010657cc2a68447090a121c3e586fd05dd020e015801f0b8a111c243406d805647b43bb8627115211040ca801f088e19644fa80cf01a60264adf80770a321c8c2409163044a490493a806d252901de141858326e6083a038cd89032e3952036c25d2cb60fd419880eb0fe20dc44ed406ba6ce3bbc6a48e090c36564c0cb81ec809b56946c48ecb1e123d14019835b12e60132034c02b0cce01a46bc812f1ae101a600f802a80af01b41b8402980562aac03d84af2c0a026c17f8b85074a1fb41e483db079a2e845de878b039a4844b5784431186243c4888a0114062e543488693294222ec86d892f0a96223c1d786af061a17d2011d6fd005500861c48e7080370654010802907ea2074a3f83ed00ae0d240358061011e025c1a2968b0fde036c2bc8ad50896008c00d848310fa01da031d297174e0ecc5e5402180420e4202bc02928fe0fd440e95ef1036015c5f2916c80af042400f81090042018c08480212d1600a41fa881b28fe523c225805700e1018e20a805724d100a612d819f28fe096c0848021005206dc0348063012e095c11780db15aa189422595ed0046006c2d2848300ef4a340a992bb053101a612d80290692042406d9403003e039a031c2c7021100a612d8109004200a420a8057003e49a2014c25b0212007c12d8109004208c4a3f80db0d1e067c886866701ce00a41a98063077a0902031c0db059e126c13d842d087e1aa2014c07b0d1e10ec15c832d048210dc1b684af0189008601083210c4a036ca8d844f003e06dc56a82a90bf6500403b80e70052120c031806904222852031c9f50a622a3405c832f0422012455e893905922c6c15a933c8053036c010801f064206dca8d807701ce0f2431294010bf60aa456a8659089e1a3c23f80290046018c04185c10b9a106c04584a3157e5a5c183408381b6008400f8321036e546c03b80e707921894a0085fb15aa113c34782bb0f3a020c01480630b821734045c07b11ce026c125808b02264ad457d408baa4e12bc21688a503c62aba041c1b701b6120c934825900962bdcb4580d902a6044a03bc62503824bbc12d82e9223e43041a2821b13b501c60a6910d14f501a612c806395ee0b3c0894021aa360c84237847d08f2106420a81b70042045c31289f526e21aac2fd95ed2802019c073843d0492018a010c415083211f423c846f064218941648667087a0eac9b882670d5617eca0089f500ce0b2432286672d160082033c25b1141008608b89f5054600840eb870d09362a6a010c4950a0a21f4596823900420ed2031c65913ea27c415d83452d16018c0eb850510fa546411c818a80c7045c38686cb14fe056c08940578202015c03180611b66096c04a806680c701a41fa823300c501a60118be500ae036c2bc810108fe1fc440e85fb003e25ac312948f088a0b0403483a104921e7411e80fd06e6208a034c81d0bf611cc3f988890fe2025c15180db0af2008c014847f003e25aca47844501ce0e841f5863b0fc6170c037888c80c7025c239805701b615e4080847f07ea018c11781b712d6111416085fb07420d7405e882f00d206143204069830e) (ReplayFast.packedGroup 6 0x1be21e8f9b0f663fea032c479005e010c291847b08da10f482e8fed069601ba021c43d1ff100be291847900a2010c812844b08f611b46cd900b00b600bc8168139069656ec777402f9be200bc02d806500a63e1c0ce96730ec620dc45a838280cb37c4777862100ca087a021c47900860214225807c810b0d2c291846d08f6112c6948d9501963522021c05b08f611b404380851f42401c3d9900d032a0d2c7bd810500863b82043cded1bb21ecc6f981951ba606741a583171b750216291846d08f601bc1a5833f014e00bc03a841f010a021c0f59672810f3eac3d99026810b3d8c3d9808680cb0b3403287be80df029c03a819513a2248c082822d06423bac555856b156501960c7811f111500e62f484ee800f111c0084003802206f40038039088e0d147758349088e112c6cb843d1fea016c81387510006520a021c19d2a6500e619d844b082a00e4021806f0ab610f41348051049a0f640b640438896105401c892b0ab6436201cc55b0641001e0de8011088e0d1419d8349065e000c22580071e2a02046cb90271ea63bac032835b10e621fc145843d1fe9001e2258043087a001c6b88d571aca364c6a48d2906b600e414588812685001e042906101323abc74580071d410266310827510f620e404c8f052ce63c4204cc62104ea21e445a893710f620e4439882101320674b39937b1e9502663108f391ee64c14510855f217902163b18f051ae23dcc7579061268618844398a21104222ba021c44b1f12367478c804320c20d6c21e8ffb07fa59ca03ecd9b13f23602039c119092501c605292472941011e92090d113b50046023802b05763b2c03e8fd90c3a01cc79482bf1ece0b046c480b910ee24a445380111fae16ec0424011805601cc794804705763b2c15f8f670582362405c887b108e00cc00881e9226a4c7410b8dde802316a4015866700f602640088047057e0aec765807d1fb218747b382c11b1202e443b892900e63ca445386d310e6419c669809b04964844489890f1222250c86d807104b64bbc2d893af0d0a0d242ad84371fb61d7c2a04071813643ec6c48071032e06743a38fd5225a124c6ef4099808e00ac15d8ecb00fa3f6430e82bf1ece0b046c480b910ee24a40398f29114e21ec423887320ce00cc07f89d101aa4d1c04d809908ea3f242219120813316ec7eb407d80e63ca4008802b008e0aec76582bf1ece0b046c480b910e62354333807d1fae0a9c56a8fc92662036c2d688e680fb01cc794802b008e0aec76582bf1ece0b046c480b910f6211c239847f1f92377c05484b880e700440158047057e199c039862528020404067407380222514023864500560b0415f84850162120403980992c56096c3bd4073802225142429311075202c4023802b05763b2c1608d891fb20afc7b380b910e60474039807d0032084cac78fd3016a06747ea804d0a363f6c5f794231e8902d607f802b054654ca03ec0ff0056011c15d8ecb057e3d9c1608d89017221ec41c83d71ca901ce008802b008e0afc7b3866700f60b04b15807121f50046015804705763b2c15f8f670582362405c887b107200cc333827f04d20a8c953828d00e63ef403e80b52ce63f540268fdb01ee03a43058e5500e224fc0088fd281d300ac0668ddf090a041405d80e906cd03de31294010202109410e40b98442019430e8fdb003e3f6205ac0cd05ea03cc11e82331e5201f4023802b058236240398fbd00b60fec94e92a705c60aec7658033057e3d9c33382a310e621ec43c9067107224dc44f96731faa01347ed80b500e2006449c811f02664d747e98ddf2c5628647c996371fad02d603d8a7f048e2bd203ec18f008e00ac1608d8900e63ef402d82bb1d9600cc151934104e101ce039825b00e6011c01582c11b120afc7b3807d033a11047ea407d819a08cc17a82cb254e011c01582c11b120afc15d826914fe095c082809b1bbe182ca8d8b0111862bcc16a83cd2ad20bba039c04700560aec76582c11b1200cc151807d216e01ca03ec02b21da499a039c04700560b046c482bf1ece0a8c8ca844121ae3f540ce968b2a3643b449a809b1602110c57940478056033402380b905e60bdc119823d01ee02d40ca82e300fa15e47658f0905463d9c16484451f7a3c5c442887f114621cc25f8e55003201cc4758f45139e3f4a05cc02b008e01f43338195059202e40268fd50cd2027422280251e024adc88640b98056199c023807d032a0b247b38fdb0172156c3b18437275e067a05cc44d1fa901f645484bc808f199c16282c70c5602e407e807d074227447ec86ab0202011c06740b99b123d9c78480cd1e520bcc17280fb01720264577807106960d1400b40b9817e3d9c05c807128fe5a2c57788e701364bbc22183cd170103ee6ef89d113d501f61638d8905761a3c07e8ddf01f63e4c03e83451ca903f615d82c5009602c407e82d92d161ebc87640fd819a59fcb7e90fe81f712144a29137017603341e4926b05ee4f6407b81e50632221a03ec141020a02fc03a8117005e3c2407d8f6700e201f453f8835019a12dc42182f7273e25147e440fb820a3c2402c82a3058a568476540f589fa0a02075c3a305f1015e02b836e81a3174c28685190aa9033e94c89fe818b0d5c1a983cd264d01ce098826d07fe2a2200bc05329ae08041f792ef07da)))) (q (q (ReplayFast.packedGroup 6 0x1eaa010c195089a112c00880212702112c0088021027a523cae78ef11c123bac0cd89df0ec6047c09190ef0a723ba4371803a827b523c22586be80d7053c03d856d1d4a02d2020c3e501be213201ec13d008200f2023c0470961003e023800e804b011c012405980b201aa031c04700c500a6023802880e7011c039415380b2090a0a7c047086d038602380e0829b011c0a9414b808e116a0a2c04708c104fe023946081270164049413b80b20bba09cc0472a4504de02c853e825b011c0bd412b808e52e2094c05903a9049e02382ce824b011ca9340e7808e039a08ec04711cd046e02c89cc8233011c3634117808e496a088c0471635043e0238128821b011c539410780b21412082c0472c61040602390fe81ff011c3fa40fd808e126a07dc05911d503de02c879881df011c94b40e9808e4a3206dc04724b10366023906e81ab011c06c40d3808e25d2067c04712e100b602c802c8197011c55540b9808e2ad205ac04714fd02ae0238ab28153011c55340a780b2185204cc047154502360238aae810f011c5564085808e2b6202cc579008f0654b2d8059005622a412e94e1022e27d402387f101a61f1201cc04d07a5005e00b80318056199c03d40179b0200ac36c8d87003e00c46a08013002d00c60ca8d6900625a0c6be40319b0202140188d8713a200e2042c47d1b0e00c62238d831b0200c42ed8d84806311ec236803080fb11b46b74067825e3dba02cc8a904ba03bc4e840578d22046a01fc0571d8a004c01f8ebe80af10f402b8ec308f63afc2258d411b6e11b475e87070451015e2238ec10bb63afa021c013007f036c03e4039802601f2007c00f0142428406c40319a4a326c6bf40098916002200ec03902210036015800d003a36ec311840903ea0a8c98a401d80a605e400e8dad1ba618ac6e180311be60aac01f8d29058e512a01fc00d009a37b4279803f00b22404418883b10fe234c20885e70c364f241448df11b8a0b8c00f84f88063370c018948f1a5100c60068dd3003a36b4157812d1bda2b1c2208de4803b374c006801d1a5200c46f6804d1be611046f289dd1b8607ec046403180620d2c6f94031803a34a4006861f295e13c43b188cf126e4c14046401d801a0d2c2268df3066637b46e584f10ec607644e4835903de370a006cddf00ae37b40218dad001a066400e400d80ce36ec02b8ded008636b40188df309ea06f46ef844b001a34a2033c0311be6015c6f680531ba61d8c6ef844b008607046d68d290332067c57f40319bbe019c2258d29008636b401880571bda06f40ca8dd30382274482e96731062208443f810f010a199c15d8dc3217a3c5c2998a96810b377c02b804300ce06546f6810f1ba6112c69481bd1b5a00c482e9673106e21540e0935f1bd614444c440679bbe010c6d6803100ae37b40de8dbb032a374c25f887b1072112c694967320b9010e0de8ddf0006001c0218df100ce0cdc0428dbb0c3a09cc43b89290d32229c3388dc51bce10f41fb40858696019e0038ddf037a000c0218df100ae37b46f98619010a374c3b18087089634a40ce80670e2224ec45c8382811b0ccc6e54087800637640428dd300ae37b43b180071bbe06f40218df10c3236ec139894110ee17c440940859bbe06f400180431be218646ec80571bda014c6dd827310f221dc49b89290652372c1ba8def08da26ac6f340678666019a02bc4471bbd00c6018801d889634a200ac6af1129004e34f86a502e615e40ca81b70cce1b7436f81070ca2081402681df03e202140098a0713062a1c1a9834f104e200a009c1950d4a1a7c36e86df036e041c32881730af2081433381df010a08fc0f8804d041604ec1a9834f0026049c4bf898b053e0074543903f289a209c36d8a2a80270654352869f0276199c36e81b7089a1b7c083865103be05cc2bc820503e20134042834f00260d4c3fb8125036a06bc17a829500ae0f8c10e85370405004e0b98579002600544bf8227077627ea042c1f10cce05cc2bc90e919d6463400a89b30eae262c1dd84b480df01bc6b6407d887a099c24d406f891635ba033c6e71b950196b5c904a80bf2604a8b405d80ba364469a84f51b1501761c4837880a3565449e8d228087065423c804300a2051432c81fe80a311bc02180db0c5e065402e805108fa111c22581b706420192021c043005f0654b0d40078022111c0038011037a000c02f802f00de1edc811806706960d0c28b87b70a1601f42258d9880fb1874139887b10721edc0ce8033269610f47fb406f80be00bc033834303063eb47d5844b1b02017c01780670a4e18cc3d29479011a3cfc7d4834b09ae142c30e803304ea21cc4779463087a3e6a033c039021a3ec202fc415032a1e94021818308de036c317805d00a211f402f81b700cb039ca00806680bf017c199847d032a1e9402180510056023c04e8a392b6d017e3d2804300be06541a7405f8f4a010c0db8016808706542938043280617ea021c223146500be3d2805d00a23ebc01c86330a4e0d0c28b802f0e6a1994021898f074e2cb2021c5272052409480f84d72cb600a2017c039066e3d5c1a185270c6640a481287a500a2180c379871d0de2407c26b802f02be595c2748af714da14cc1be80aa805f27640eb88d700be076a003c011037a000c0038479005e010c03780650109) (ReplayFast.packedGroup 6 0x9c09f8441000a111c026801d006a010c00480111a923bc47708ebf0ce202da004c1c50db200a40288d450012351a028c6d9021601b449e87b90ce2233438380891dcd00a636c81c51a863b1c0148ec9021641ac24581b88087079c0978062806b0014223801d004e04fc02681c5088200d40288062806b111c24082130a36006402681c508823bbc7688d4f1dba042c02d89612586063c15182ad2b1e56dc5158e9101da418a00ec1e7004e04fc2238005009a071422084750fc2007401f80511dfe3b446a78edd1dfa3b1427b810b00b61ed49aa8085021a4a74087401d888e00140268011003a018c7778d491de23bb401a8235265d009e0028447009a010c008805f00c6009c7774063888e4cdc00840279a923bc474a80271dd9017e10980728087111c002804d038a110401f804300a34cdc6c789a31f89010e2238005009a07142208ed11a9e3b74085805b039100fe0f3812e804f1ec40134037832a01340844029807e3b4c3d98ed0802f0394007c00f001600440158667005e019a007c44b001735c40058d77001e35ac22385db0101002e02f800f1ad611ec0058d3f1a46003c6b580431af2326c03e400b801e35ac0058d7b01e211b40148345002d00a66b78d23001e35ac0218d790c321ecc82f843d00dd002e014800b001e35ac0218d791af61864691803708da35bc54086d912ed00a6007847b1ad5003e00780051af1003e0288029001d014600780f100a100a602883450052005a028c409039500a620481cb02f2003c027861b08121a3c02888cd1252018c02f8d7b11e619c46b780bb0052139427b84d5026635dc01684cd01f22462014c61b00a22334494805f1af6233c49b82c2801f10240348071001635ac6088079002e003c6918063059600a41968d6080f3002c6b580f51a46003e0388d6b14f2002c04180791aa6017c6bd84fd211e232446988cf119a216449b8929001e0b0c00b400f80be35ec27e804b0c360fe403d832d1ac2003c37382870d2207e2041c1c300e3002c69f8d6b00be544c6bd406380c601a602f8d7a80c73574034800b00c6072a034cd231aba02943398d6b09fa423c4ea924b1192419c17f94a080c70ccc1a28d6105a2005a020c5bb220e244449790db121e22ec48d84af10160f84b6f92df039a58543c588c301821eec3738171008220ac06e80708073065401c405f832a01a202ac0050cbd00a630c80a2802700ac1ce802b25de00a44f880130b62560a009c05500be00ac01480cd047a0bd417b9137058207041e3801280bf00a412d92ef019a00ac02a823d02fe0bd416983b90032024a02ac0290056096c98640298056033402a8029012a0bd416081ba8053156c01591f7100a00a412d866700f6033408e96fd21da026c12585bb091a244486d805f00c601acb0a808302de02749514083839a0f842dd82e7210a040c04c406ba55202a2031d2ef0792096c0a081b3068a07f40e389da80bf47dc3f892ef03020dc4197805e80ab096c01590ed04b603340158055003206a41ff826102ae054a02ad1370056001402a809d057612dca4e80b113cd015601580cd00aa017e8fb87f1249a0e3c08a839280ab00ac026892d000a096c5029137026a1824a3b89e68027020c015866700362f94242840925de03f400140058056546c02a81952d16026c00d855b002601ec002802b172e01fc347811d004a17f417080a905fe259a02ac00500562e5c00995ef00fe01541e690ed01ce08cc2114055800a00ac5cb807f0fda0654b45809b0036156c00980cd0d1e018c427827f00aa17f457994ab1721015658094ab173d00a640b9164800b0654a3f801300f600a417f80050036156c347862500aa01fc2c1937101ce0f2402f8b89171e09440f1405f802617ecaf785eb00f600ac0ca868f158a1e7413f890b04a2244c42e806b010e017c5cc81e3173d021e5e181e3179501ae58081e315f50156009801b04c6004caf785fb005e18940538be90bd601ec01482ff000a006c2ad858326e2039c03580550f3901ae34783cd12cd015600995ef0056189407b85fb014e19fc066821b051e08e407985a7026e132423c847f02a6221c00c8054805f113400d4029800a02d4127801300f6204401480cd0036156c312806b013605242dc91711222436c043802f0792025ca37808c812f1e5431283c90f9e1f5c0fe8219038e041c2d1867f047e029a043c0290036156c009807b1022001405a824f00d6026c8b88911125e1a3c3559401017219fc2de80a9010e02343d093b323f20f24267845d0aea02aa043c0290036156c009807b102245c4488892f121e241400280b502921a3c8bf81cf197e021c1e487030aea039a035c013032a1a3c88586ab01722fa404681e3079244d2002c029002601ec00d855b0d1e16042bb8625000a02ac043880d0e7a44f435580b90e1601ac5f48253011901ae015868f013606fc1e49666800b004c03d82ff0056065404e86250036156c347966723ee205caf785fb2d160f344b381bb000900a6009807b0056049c065802905fe2eec5c287ed172a1ae457b809d098e18940dd821a807f00fc75c403ba9fa244c4a188ab0ada203c1be81752a120d842248190804300ac010801f05820b1c1518195009a079c22580110cd22f9404b896d266e29c41428e090c3610c4066806b023e)) (q (ReplayFast.packedGroup 6 0x34001801b0002002c151802500fe4d9c6c78d631b16187400980111a6a443409084d502b1004601b8017001a000c9c782a304e221dc44d887b11a200049ba80111b1e1b6452a830880370094137800900a1005e012819504de007c1a980090035000600b801b0001005e1378195004a000400f800906a50006010802f00660654151826f001209c4001887b10724d9c00b8f6f033a0124000402180660a8cacb800300420b8c02a402184de065400682c9008a000c151802f004a00841a4803707da0fbc011803d04621fc40ce8371267a0a5a010c26f032a0a8c012834f009e546c010405590ee226c9b38011021605f2022c009005f09bc0ca800d00aa00bc00181c1008a02d4024c10b0509011602487d8805f0a8c9b3861d00aa000c0ca800d005e011202ac19504de0094028c04d06a501160648010807b189c006826f00fe00d2012c0030049009e06f80e3018d00960158397007a09bc012800d05920a440228663004d0116009802504de0034164828d264e00f402596f507a2011c0228f0114e1012e004804d06ad009e18d80a7080e0b5426f9218804b00ac1cb8025007a44d2012c02b007a00341518025066e1bd402696f52c364dbc01184d5240600ba012c025031e008a012c03d2dea0094137803d06ae0014b0d96f5001a0c2c170804b0062026c3318023006a009c1af806a807b0cbc198832504de00f400d81c5001a02f443d88d100a24e0402e950703ed014601e800d038209bc017802b136a008c3f680c4805f00bc0058d8b033634d201ec325000a01449b3803104de003401e81c504ea21ec41c844100221b6402d8e5d1b1e4d247e24051801a0acc158800a805f43d4acf400d800600340de802b011e4d9ca8d96fd006e014402a802e80a306f49b38005001a046c122802f803a0042010c0150062009c17f968b079a02a404d88c30be6110a006c1bd04de00ac160807f089a0084017844526ce000c006801d24d60a94011856d1095011625780308047004c031401580fe0a9c5c780990046068412887a500560e5c009805100622bbc01289ed00be165c2b682e1121e24445c0896721b624bc00a400784a2093c05a4003832a004cb45844708960e44334843d0c52000c00e949b00b2106406a831f14ce0112001d68b088e112c1c886690136000c08980b5082a2bdc88685b900ee520a001c44708960e443348409000e000c01b961b179602e4580856d290501260ce808a808b520c023403b973e2c0401d8bca805b0334009802d02a60a4c012404380ce02e200ac5bb0d2600540328045088501060e68809095e16ec0204039807225b201bc0230136012c1ed804901aa036408c80370062012405f80cd127201ac0218443004d012e0ca80490046035405680ff00e6012c0d383908097535c93880490046035405980ad0fe6222400e804b00d2143c0118073054610540b284d501e202441e88f0080d3008c02480d50166012c20a80050901012e01192ef028900de01583cd072e44d41cb803701b6045c0578068806f0e5c01b8101009603fc034c09f078900de1cb8357072e0fbc3f7839700d20a9c03681e11486599c09c80e901b6041406b804d006d01b608883ef07da1fc411781ad078a0cd40a5943d00de0b22034c2a7072e0fbc3f8806900d901be30094a5054101b623a966707da217c00e8063045e06b41e283370296035c28c811280d311d423d811103c2290c25183ed01d2035c11885c10a32034432a406780620c045b5406395de02d4030c2ff0061010602081430bfd011639d8739112900fe8838911125e436c48788bb04a220443c596152dbe1d1c46192df0796426489380c30242528418688931122215c49b8151007e1c4a020d1071222436c1288041028e1d1a00ac8bb102258543c592df2dbe4bfc1e588c30bba449c3738014807f441c489894310225c0a00bcef926ce3f92007c075001e005c9c0948f008a113400d8eb7007e0082022c01300c201d400780170546480ca478eaf00ea003c022861b002e102c466892911922084047844d0102523c36c896f213e3ab474980bb088a0b0407d81a2808b004c00b844d00ea003ca47801b00c63ada00bc075001e113404084d909d6005c26a948f0036004c03082a3011e01149b38eb6808b01841518075001e1024022896926ce563c758404580ea003c30d9337008a01d40078eb11b6a03ec59680a1068100e600893671c12352476b8ac71de100de29586f3032a00dc01c813b051a0b545414009889a0022031c0610546480a02fc031095e026202dc1e700cd00960f3802480a3079c0a7404f83ce0382021c1e7029900d60f380ea8053079c100402783ce047200ec1e701f900360f380ee80130024315804f00a603c42208005088e013424384850a360ccc8748345001a0aec00e400d805619a42208026801311040028447009a00640048487090a146c01586690cc6003494e8059019a04a42528133026208cc01389570b6900360158669000a111c00484870a361214220800d072e009e0f38013062a0092006c02b0cc600142238009090a11040068019009a0cec15f8329003b0fdc517400d805600142238009090e146c00c804d05920a3400680132dfa56da006c1e7005619a400284470012121c28d821528fe004c03d812d024a003403195008013) (q (ReplayFast.packedGroup 4 0x140018029002a0404a614001832a00c4000947f2dea012c084800b001212bc01d82ff0089002e000804b07de1fc41f682312dea5a2ca3f800500163c0488685552516437c3998a7d25760074006400980620004025810907de1fcc1f6823304625bd4b45800506ae004417f80192b6e05747808045003600f4016891d00661b12000c03107b600042578b0100fe2f2c02186b905fe01145cf4001832a0f241e683d9013601fc0208005001200040058f01221a1d1426a856d00620f6404d83cd15e62bc401184af0b7600fa005c031003e1b640054001801204241e483cd07b2026c03f8041049600140018663004a3c04886802f001e005c01b80350ec600040104017818a14b2007c031001e1d8c2578016805f042483295d300a242440c6801d00460cbc0894025806220240028081003e00bc012875f0da61b643d38871121e1bda004c04d079a00ac018844d00120a8c220844705fe013c00e8038808300c45098a17174e010457f4011803e00443d9802480470b8c0114015812a0052000c001148901465628014809f11ac00a40498ffe0052022c7ed002900f617b801480670b4c00a402f800231ca012c0011df500860008d50803f000477c401b85ea005200bc0011de100460008ec0801b0004776400b9dd600060158017032a) (ReplayFast.packedGroup 2 0x2600ac018800100fe011c02286b307ca0e3405a80ab0ada001c40880cf01a65bf4a8d82e1013602e4054812b0b2e16ec3c581cd0bfa0fc4487891110e2471434990db0e6e1cec3af874724ae015c0a3883f004d0006009802b0002014c001806105760122001c07f0002014cb4583cd00c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35938 : (runProg 6 (evenMask 217) (s35938,get4 s35938 0) p35938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h48 h86 h88 h90 h96 h100 h102 h104 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3260 127),Z7787,(R u1 Z3 1)⟩,⟨Z696,(R (R Z4285 u22 22) u86 86),Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5862,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),Z7040,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3500,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z922,Z4738,Z922,Z922⟩,⟨(R (R u102 Z1971 102) u104 104),Z6248,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2733 113),Z7165,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z354,Z3722,Z354,Z354⟩,⟨(R u24 Z1201 24),(R (R Z4951 u22 22) u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2158,(R Z6636 u104 104),Z2158,Z2158⟩,⟨Z2961,(R Z7300 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z544 79),Z4020,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1418 u26 26),(R (R Z5315 u22 22) u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u100 Z2288 100),(R Z6832 u104 104),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u116 Z3117 116),(R Z7667 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3318,(R Z7822 u104 104),(R u65 Z26 65)⟩,⟨Z723,Z4324,Z723,Z723⟩,⟨Z1782,Z6012,Z1782,Z1782⟩,⟨(R u49 Z2550 49),Z7078,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z194,Z3557,Z194,Z194⟩,⟨Z969,Z4783,Z969,Z969⟩,⟨(R Z2025 u104 104),Z6408,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 Z2787 102),(R Z7220 u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3773,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1280,Z5042,Z1280,Z1280⟩,⟨Z2179,Z6714,Z2179,Z2179⟩,⟨(R u90 Z2998 90),Z7422,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z588,Z4072,Z588,Z588⟩,⟨(R u90 Z1436 90),(R (R Z5356 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2343,Z6874,Z2343,Z2343⟩,⟨(R u127 Z3166 127),(R Z7705 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z755 79),Z4484,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6104,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7116,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z249,Z3595,Z249,Z249⟩,⟨(R u116 Z1006 116),Z4881,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2115,Z6488,Z2115,Z2115⟩,⟨(R u127 Z2840 127),Z7243,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z459,Z3858,Z459,Z459⟩,⟨(R u90 Z1329 90),(R (R Z5082 u22 22) u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2204,Z6753,Z2204,Z2204⟩,⟨(R u63 Z3031 63),Z7587,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z615,Z4140,Z615,Z615⟩,⟨(R Z1495 u95 95),(R (R Z5406 u22 22) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u102 Z2379 102),Z6916,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3208,Z7736,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4668,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1900 102),Z6176,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 Z2688 116),Z7139,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u15 Z309 15),Z3663,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1075,Z4916,Z1075,Z1075⟩,⟨Z2142,Z6568,Z2142,Z2142⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7265 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z499 90),Z3884,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1366,(R (R Z5201 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u48 Z2248 48),Z6806,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3083,Z7632,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z658 79),Z4232,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5822,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6995,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3228,Z7758,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3266 63),(R Z7799 u104 104),(R u1 Z7 1)⟩,⟨Z705,(R (R Z4296 u22 22) u86 86),Z705,Z705⟩,⟨Z1712,Z5960,Z1712,Z1712⟩,⟨(R u113 Z2534 113),(R Z7046 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3506,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z940,Z4751,Z940,Z940⟩,⟨Z1977,(R Z6268 u104 104),Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z7176,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3739,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u32 32),Z4985,(R (R u24 (R Z1208 u22 22) 24) u32 32),(R (R u24 (R Z1208 u22 22) 24) u32 32)⟩,⟨Z2166,Z6656,Z2166,Z2166⟩,⟨Z2976,(R Z7355 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z555 79),Z4038,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1423 90),(R (R Z5322 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2302,(R Z6841 u104 104),Z2302,Z2302⟩,⟨(R u63 Z3127 63),(R Z7672 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3324,(R Z7828 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z732 15),Z4352,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),Z6032,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7098,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3572,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z973,(R (R Z4791 u22 22) u86 86),Z973,Z973⟩,⟨(R u48 Z2038 48),(R Z6424 u104 104),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u102 Z2796 102),Z7228,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3813,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1317 90),Z5049,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2183,(R Z6724 u104 104),Z2183,Z2183⟩,⟨Z3005,(R Z7446 u104 104),Z3005,Z3005⟩⟩,⟨⟨Z595,Z4098,Z595,Z595⟩,⟨Z1447,(R (R Z5362 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2348,Z6889,Z2348,Z2348⟩,⟨Z3184,(R Z7712 u104 104),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z760 15),Z4504,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1859 100),Z6125,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2634 113),Z7122,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3632,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1017 u88 88),Z4886,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2122,Z6512,Z2122,Z2122⟩,⟨(R u127 Z2849 127),Z7249,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z472,Z3866,Z472,Z472⟩,⟨(R u90 Z1333 90),(R (R Z5087 u22 22) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2214 u47 47),(R Z6757 u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3045 127),Z7596,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4168,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1500,(R (R Z5416 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2384,Z6961,Z2384,Z2384⟩,⟨Z3214,(R Z7741 u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4688,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,Z6196,Z1913,Z1913⟩,⟨(R u116 (R u100 Z2693 100) 116),Z7147,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3688,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1135 24),Z4931,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2146,Z6584,Z2146,Z2146⟩,⟨(R u49 Z2926 49),(R Z7272 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3946,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1381,(R (R Z5206 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u48 Z2255 48),Z6818,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3095 u52 52),Z7646,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R u96 Z1645 96),Z5830,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2510 49),Z7010,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3240 63),Z7765,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 (R u48 Z3272 48) 63),Z7804,(R u1 Z18 1)⟩,⟨Z714,(R (R Z4304 u22 22) u86 86),Z714,Z714⟩,⟨(R Z1736 u36 36),Z5981,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2538 113),Z7051,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3522,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z950,Z4761,Z950,Z950⟩,⟨Z1984,Z6288,Z1984,Z1984⟩,⟨Z2755,Z7186,Z2755,Z2755⟩⟩,⟨⟨Z390,Z3759,Z390,Z390⟩,⟨(R Z1260 u26 26),Z5029,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2170,Z6672,Z2170,Z2170⟩,⟨(R Z2987 u26 26),(R Z7363 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z567,Z4048,Z567,Z567⟩,⟨(R u96 Z1427 96),(R (R Z5340 u22 22) u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2315,Z6847,Z2315,Z2315⟩,⟨(R u127 Z3151 127),Z7688,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z7836,(R u1 Z37 1)⟩,⟨(R u79 Z743 79),Z4424,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1798 100),Z6056,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2574 113),Z7107,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3581,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z981 24),(R (R Z4796 u22 22) u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6448,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z7232,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1321 90),(R (R Z5057 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2188,Z6732,Z2188,Z2188⟩,⟨(R u90 Z3010 90),Z7479,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z605,Z4112,Z605,Z605⟩,⟨Z1471,(R (R Z5395 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2354,Z6900,Z2354,Z2354⟩,⟨Z3194,(R Z7717 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4628,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1871,(R Z6144 u104 104),Z1871,Z1871⟩,⟨(R u116 (R u100 Z2679 100) 116),Z7128,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨(R u102 Z282 102),Z3639,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1048 u22 22),Z4892,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2134,Z6540,Z2134,Z2134⟩,⟨Z2859,Z7255,Z2859,Z2859⟩⟩,⟨⟨(R Z483 u26 26),Z3875,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1337 90),Z5177,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2236,Z6763,Z2236,Z2236⟩,⟨(R u127 Z3056 127),(R Z7612 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4188,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u96 Z1530 96),Z5637,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u102 Z2394 102),Z6973,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3220,Z7747,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4708,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1957 102),Z6212,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2706 49),(R Z7153 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3701,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4939 u22 22) u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2150,Z6600,Z2150,Z2150⟩,⟨(R u113 Z2943 113),(R Z7277 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z3985 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1390 u95 95),Z5289,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u100 Z2270 100),(R Z6822 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u116 Z3105 116),Z7651,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z682,(R (R Z4261 u22 22) u86 86),Z682,Z682⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5844,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2518 49),(R Z7020 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z7775,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3295 127),Z7814,(R u65 Z22 65)⟩,⟨Z718,(R (R Z4308 u22 22) u86 86),Z718,Z718⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5996,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2546 49),Z7062,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u100 Z185 100),Z3546,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z964,(R (R Z4768 u22 22) u86 86),Z964,Z964⟩,⟨(R Z2002 u47 47),Z6328,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7200,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3763,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1267 90),Z5037,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2174,Z6696,Z2174,Z2174⟩,⟨Z2992,(R Z7382 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z580,(R (R Z4058 u22 22) u86 86),Z580,Z580⟩,⟨(R u96 (R u90 Z1432 90) 96),(R (R Z5347 u22 22) u86 86),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2326,(R Z6865 u104 104),Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z7697,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,Z7845,(R u1 Z41 1)⟩,⟨(R u79 Z748 79),Z4452,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z6080,Z1817,Z1817⟩,⟨(R u49 Z2606 49),(R Z7111 u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3587,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z999,Z4826,Z999,Z999⟩,⟨Z2108,Z6464,Z2108,Z2108⟩,⟨(R u63 Z2824 63),Z7238,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1325 90),(R (R Z5075 u22 22) u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2193,Z6743,Z2193,Z2193⟩,⟨(R u63 Z3019 63),(R Z7571 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z611,Z4124,Z611,Z611⟩,⟨Z1481,(R (R Z5400 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u48 Z2361 48),Z6908,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3198,Z7729,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3420,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z789 79),Z4648,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1894 u38 38),Z6156,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z7132,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨(R Z294 u86 86),Z3647,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),Z4902,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2138,Z6548,Z2138,Z2138⟩,⟨(R u24 Z2875 24),Z7259,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨Z1341,(R (R Z5193 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2241,Z6774,Z2241,Z2241⟩,⟨(R u127 Z3063 127),(R Z7617 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4192 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 (R u90 Z1538 90) 96),Z5817,(R u96 (R u90 Z1538 90) 96),(R u96 (R u90 Z1538 90) 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6985 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,(R Z7752 u104 104),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z152,Z3493,Z152,Z152⟩,⟨(R u90 Z904 90),Z4728,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1967 102),Z6228,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2719 49),Z7158,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3715,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1181 u95 95),(R (R Z4946 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2154,Z6616,Z2154,Z2154⟩,⟨(R u113 Z2953 113),Z7285,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3992,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1402,Z5296,Z1402,Z1402⟩,⟨Z2278,Z6827,Z2278,Z2278⟩,⟨(R u116 Z3112 116),Z7659,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z691,(R (R Z4266 u22 22) u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5854,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2526 113),Z7027,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R Z7780 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R Z3263 u95 95) 127),Z7793,(R u1 Z4 1)⟩,⟨Z697,(R (R Z4287 u22 22) u86 86),Z697,Z697⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5872,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),Z7041,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3501,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z925,Z4743,Z925,Z925⟩,⟨(R (R u102 Z1972 102) u104 104),Z6252,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2738 113),Z7166,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3726,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R (R u24 (R Z1203 u22 22) 24) u32 32),Z4960,(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R u24 (R Z1203 u22 22) 24) u32 32)⟩,⟨Z2159,(R Z6640 u104 104),Z2159,Z2159⟩,⟨Z2965,Z7331,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z545 79),Z4024,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5319 u22 22) u86 86),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R Z2291 u112 112),Z6834,(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3120,(R Z7668 u104 104),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3319,(R Z7823 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z726 15),Z4340,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1783,Z6016,Z1783,Z1783⟩,⟨(R u49 Z2551 49),Z7081,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3559,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z970,(R (R Z4784 u22 22) u86 86),Z970,Z970⟩,⟨(R Z2027 u104 104),Z6412,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2790,Z7221,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z415 1),Z3774,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1287,Z5044,Z1287,Z1287⟩,⟨Z2180,Z6719,Z2180,Z2180⟩,⟨(R u90 Z3001 90),Z7424,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,⟨(R u96 Z1437 96),(R (R Z5358 u22 22) u86 86),(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2344,Z6876,Z2344,Z2344⟩,⟨Z3175,Z7706,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4488,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u100 Z1853 100),Z6108,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7117,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z258,Z3596,Z258,Z258⟩,⟨Z1010,Z4882,Z1010,Z1010⟩,⟨Z2116,Z6492,Z2116,Z2116⟩,⟨(R u127 Z2841 127),Z7244,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z460,Z3860,Z460,Z460⟩,⟨(R u90 Z1330 90),(R (R Z5083 u22 22) u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2210 u47 47),Z6754,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3036 63),Z7588,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z616,Z4144,Z616,Z616⟩,⟨(R Z1496 u95 95),(R (R Z5410 u22 22) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2380,(R Z6925 u104 104),Z2380,Z2380⟩,⟨Z3209,Z7737,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4672,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),Z6184,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z7141,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨(R u15 Z314 15),Z3665,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1129,Z4920,Z1129,Z1129⟩,⟨Z2143,Z6572,Z2143,Z2143⟩,⟨Z2912,Z7266,Z2912,Z2912⟩⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨Z1369,(R (R Z5202 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u48 Z2249 48),Z6808,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3087,(R Z7636 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),Z4236,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5823,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6996,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3229,Z7759,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 (R u48 Z3267 48) 63),(R Z7801 u104 104),(R u1 Z8 1)⟩,⟨Z708,(R (R Z4301 u22 22) u86 86),Z708,Z708⟩,⟨(R (R Z1733 u36 36) u38 38),Z5964,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2535 113),Z7047,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z175,Z3517,Z175,Z175⟩,⟨Z941,(R (R Z4752 u22 22) u86 86),Z941,Z941⟩,⟨Z1978,Z6272,Z1978,Z1978⟩,⟨(R u113 Z2745 113),(R Z7181 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3745,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1235,Z4986,Z1235,Z1235⟩,⟨Z2167,Z6660,Z2167,Z2167⟩,⟨Z2977,Z7356,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z556 79),Z4040,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1424 90),(R (R Z5324 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2305,Z6843,Z2305,Z2305⟩,⟨(R u63 Z3128 63),Z7677,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,(R Z7829 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z735 15),Z4360,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),Z6036,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7101,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z218,Z3575,Z218,Z218⟩,⟨(R u24 Z975 24),(R (R Z4792 u22 22) u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u48 Z2039 48),Z6428,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2801 u86 86),Z7229,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z429,Z3816,Z429,Z429⟩,⟨(R u90 Z1318 90),Z5050,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2184,Z6726,Z2184,Z2184⟩,⟨(R u90 Z3006 90),Z7448,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z599,Z4100,Z599,Z599⟩,⟨Z1452,(R (R Z5390 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u48 Z2349 48),Z6891,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3186,(R Z7713 u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3395,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4508,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6132,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2635 113),Z7123,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3633,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1023,Z4887,Z1023,Z1023⟩,⟨Z2130,Z6516,Z2130,Z2130⟩,⟨(R u127 Z2850 127),(R Z7250 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3868,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1334 90),Z5167,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2217,Z6759,Z2217,Z2217⟩,⟨(R u127 Z3049 127),(R Z7598 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4172,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1510,(R (R Z5417 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u102 Z2391 102),(R Z6964 u104 104),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3215,Z7742,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4692,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z6200,Z1923,Z1923⟩,⟨(R u116 Z2695 116),Z7148,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3690,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1167,Z4934,Z1167,Z1167⟩,⟨Z2147,Z6588,Z2147,Z2147⟩,⟨(R u49 Z2930 49),(R Z7273 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3976,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1382,(R (R Z5207 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2258,Z6819,Z2258,Z2258⟩,⟨(R Z3096 u52 52),Z7647,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z676,(R (R Z4254 u22 22) u86 86),Z676,Z676⟩,⟨(R u96 Z1648 96),Z5835,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u49 Z2511 49),(R Z7016 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),Z7768,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3291 127),Z7807,(R u65 Z19 65)⟩,⟨Z715,(R (R Z4305 u22 22) u86 86),Z715,Z715⟩,⟨(R Z1737 u38 38),Z5984,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2539 113),Z7052,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z181,Z3524,Z181,Z181⟩,⟨Z951,Z4763,Z951,Z951⟩,⟨Z1989,Z6292,Z1989,Z1989⟩,⟨Z2764,Z7190,Z2764,Z2764⟩⟩,⟨⟨(R Z400 u88 88),Z3760,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1262 90),Z5030,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2171,Z6676,Z2171,Z2171⟩,⟨(R Z2989 u26 26),(R Z7370 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z568,Z4052,Z568,Z568⟩,⟨Z1428,(R (R Z5344 u22 22) u86 86),Z1428,Z1428⟩,⟨(R Z2317 u47 47),(R Z6849 u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3152 127),(R Z7690 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z7839,(R u1 Z38 1)⟩,⟨(R u79 Z744 79),Z4440,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1799 100),Z6064,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2575 113),Z7108,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3582,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z982 24),(R (R Z4797 u22 22) u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,⟨(R u63 Z2815 63),Z7233,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1322 90),Z5066,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2189,Z6736,Z2189,Z2189⟩,⟨(R u90 Z3011 90),Z7485,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z606,Z4113,Z606,Z606⟩,⟨Z1478,(R (R Z5396 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2355,Z6901,Z2355,Z2355⟩,⟨Z3195,Z7719,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3415,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z785 79),Z4632,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1885,Z6148,Z1885,Z1885⟩,⟨(R u116 Z2680 116),Z7129,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u102 Z286 102),Z3641,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1063,Z4896,Z1063,Z1063⟩,⟨Z2135,(R Z6541 u104 104),Z2135,Z2135⟩,⟨(R u24 Z2863 24),Z7256,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z484 u26 26),Z3876,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1338 90),Z5178,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2237,Z6767,Z2237,Z2237⟩,⟨(R u127 Z3057 127),(R Z7613 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4189 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),Z5641,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2397 u112 112),(R Z6975 u104 104),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3221,(R Z7748 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z139,Z3488,Z139,Z139⟩,⟨(R (R Z886 u22 22) u26 26),Z4722,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1958 102),Z6213,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2707 49),(R Z7154 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3703,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4940 u22 22) u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2151,(R Z6604 u104 104),Z2151,Z2151⟩,⟨(R u113 Z2946 113),Z7278,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z3986 u22 22) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1392 u95 95),Z5292,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2272,Z6823,Z2272,Z2272⟩,⟨(R u116 Z3106 116),(R Z7653 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z688,(R (R Z4262 u22 22) u86 86),Z688,Z688⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),Z5845,(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨(R u49 Z2520 49),(R Z7021 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3250 127),(R Z7776 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R u96 Z3297 96) 127),(R Z7818 u104 104),(R u65 Z23 65)⟩,⟨Z720,(R (R Z4310 u22 22) u86 86),Z720,Z720⟩,⟨(R u100 Z1753 100),Z6000,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2547 49),Z7067,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3547,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z965,Z4772,Z965,Z965⟩,⟨Z2015,Z6336,Z2015,Z2015⟩,⟨(R (R Z2779 u22 22) u38 38),Z7215,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3764,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1268 90),Z5039,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2175,Z6700,Z2175,Z2175⟩,⟨Z2994,Z7387,Z2994,Z2994⟩⟩,⟨⟨Z581,(R (R Z4059 u22 22) u86 86),Z581,Z581⟩,⟨(R u96 (R u90 Z1433 90) 96),(R (R Z5349 u22 22) u86 86),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2327,(R Z6867 u104 104),Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z7698 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,Z7848,(R u1 Z42 1)⟩,⟨(R u79 Z750 79),Z4460,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1846 100),Z6084,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2608 49),Z7112,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3589,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u116 Z1000 116),Z4837,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2110,(R Z6468 u104 104),Z2110,Z2110⟩,⟨(R u63 Z2826 63),Z7239,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3849,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1326 90),(R (R Z5076 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2197,Z6747,Z2197,Z2197⟩,⟨(R u63 Z3023 63),Z7572,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z612,(R (R Z4126 u22 22) u86 86),Z612,Z612⟩,⟨Z1482,(R (R Z5401 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u48 Z2364 48),(R Z6910 u104 104),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3200,Z7733,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3432,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4652,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1896 u38 38),Z6164,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u116 Z2684 116),Z7133,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z300,Z3649,Z300,Z300⟩,⟨(R Z1071 u86 86),(R (R Z4905 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2139,Z6552,Z2139,Z2139⟩,⟨(R Z2880 u52 52),Z7260,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u90 Z491 90),Z3881,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1343,(R (R Z5195 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2242,Z6775,Z2242,Z2242⟩,⟨Z3068,Z7622,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),Z4196,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R u90 Z1539 90) 96),Z5818,(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨(R u48 Z2465 48),Z6987,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3225,(R Z7753 u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z158,Z3495,Z158,Z158⟩,⟨(R u90 Z905 90),Z4732,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1968 102),Z6232,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2727 113),Z7159,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3716,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1188 24),(R (R Z4947 u22 22) u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2155,Z6625,Z2155,Z2155⟩,⟨(R u113 Z2955 113),Z7286,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4000,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,Z5297,Z1403,Z1403⟩,⟨(R u100 Z2282 100),Z6828,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3113,(R Z7660 u104 104),Z3113,Z3113⟩⟩,⟨⟨Z693,(R (R Z4268 u22 22) u86 86),Z693,Z693⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5855,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2527 113),Z7029,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R Z7781 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3264,(R Z7797 u104 104),(R u1 Z5 1)⟩,⟨Z702,(R (R Z4288 u22 22) u86 86),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5886,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),Z7043,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3503,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z926,Z4745,Z926,Z926⟩,⟨(R (R u102 Z1973 102) u104 104),Z6256,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2739 113),Z7169,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3733,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z4964,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2163,(R Z6648 u104 104),Z2163,Z2163⟩,⟨Z2966,(R Z7336 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z550 79),Z4028,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z5320 u22 22) u86 86),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2295,Z6835,Z2295,Z2295⟩,⟨Z3124,(R Z7669 u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3320,(R Z7825 u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z727 15),Z4344,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1786 u36 36),Z6024,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7095,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3560,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z971 24),(R (R Z4786 u22 22) u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z2028 u104 104),Z6416,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2791 102),Z7225,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z421 1),Z3810,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1315 90),Z5045,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2181,Z6720,Z2181,Z2181⟩,⟨Z3002,(R Z7427 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z591,Z4092,Z591,Z591⟩,⟨(R u96 Z1438 96),(R (R Z5360 u22 22) u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2345,Z6877,Z2345,Z2345⟩,⟨Z3177,Z7708,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z758,Z4492,Z758,Z758⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6120,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7119,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3613,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u116 Z1011 116),Z4883,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2119,Z6496,Z2119,Z2119⟩,⟨(R u127 Z2846 127),Z7246,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z466,Z3861,Z466,Z466⟩,⟨(R u90 Z1331 90),(R (R Z5085 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2211 u47 47),Z6755,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3037 63),(R Z7590 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z617,Z4160,Z617,Z617⟩,⟨(R Z1497 u95 95),(R (R Z5411 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u102 Z2382 102),(R Z6939 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3211,Z7739,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4676,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),Z6188,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z7144,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3680,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1130 24),(R (R Z4921 u22 22) u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2144,(R Z6576 u104 104),Z2144,Z2144⟩,⟨(R u49 Z2920 49),Z7267,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z501 90),Z3886,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1375,(R (R Z5203 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2252,(R Z6811 u104 104),Z2252,Z2252⟩,⟨(R Z3092 u52 52),Z7643,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z660 79),Z4244,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5825,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z7002 u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u63 Z3233 63),Z7761,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3269 63),(R Z7802 u104 104),(R u1 Z9 1)⟩,⟨Z710,(R (R Z4302 u22 22) u86 86),Z710,Z710⟩,⟨(R (R Z1734 u36 36) u38 38),Z5968,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2536 113),Z7048,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3519,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z948,Z4755,Z948,Z948⟩,⟨Z1980,Z6276,Z1980,Z1980⟩,⟨Z2750,Z7183,Z2750,Z2750⟩⟩,⟨⟨Z375,Z3756,Z375,Z375⟩,⟨Z1248,Z4996,Z1248,Z1248⟩,⟨Z2168,Z6668,Z2168,Z2168⟩,⟨Z2979,Z7357,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z557 79),Z4044,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u96 Z1425 96),(R (R Z5325 u22 22) u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2312,Z6844,Z2312,Z2312⟩,⟨(R u63 Z3136 63),Z7680,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3326,(R Z7832 u104 104),(R u65 Z34 65)⟩,⟨(R (R u15 Z741 15) u47 47),Z4364,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u100 Z1796 100),Z6040,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2572 113),Z7103,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3578,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z976 24),(R (R Z4793 u22 22) u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2040,Z6432,Z2040,Z2040⟩,⟨Z2806,Z7230,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1319 90),Z5054,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2186,Z6727,Z2186,Z2186⟩,⟨(R u90 Z3007 90),(R Z7469 u104 104),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z602,Z4104,Z602,Z602⟩,⟨Z1468,(R (R Z5391 u22 22) u86 86),Z1468,Z1468⟩,⟨(R u48 Z2351 48),(R Z6894 u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3188,(R Z7714 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3403,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z763 15),Z4512,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6136,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u113 Z2636 113),Z7124,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3635,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1037,Z4888,Z1037,Z1037⟩,⟨Z2131,Z6528,Z2131,Z2131⟩,⟨(R u127 Z2852 127),Z7251,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z481,Z3873,Z481,Z481⟩,⟨(R u90 Z1335 90),Z5169,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2218,Z6760,Z2218,Z2218⟩,⟨(R u127 Z3050 127),Z7604,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4180,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z5497,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u102 Z2392 102),Z6970,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3217,Z7743,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3463,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4700,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1955 102),Z6204,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2700,Z7151,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z331 79),Z3691,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1168,Z4935,Z1168,Z1168⟩,⟨Z2148,Z6596,Z2148,Z2148⟩,⟨(R u49 Z2932 49),(R Z7274 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z507,Z3980,Z507,Z507⟩,⟨(R Z1388 u95 95),Z5285,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u48 Z2261 48),Z6820,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3097 u52 52),Z7648,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z677,(R (R Z4255 u22 22) u86 86),Z677,Z677⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z5836,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u49 Z2514 49),(R Z7017 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7769 u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3292 127),Z7808,(R u65 Z20 65)⟩,⟨Z716,(R (R Z4306 u22 22) u86 86),Z716,Z716⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5988,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u113 Z2540 113),Z7056,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3525,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z960,Z4765,Z960,Z960⟩,⟨Z1990,Z6300,Z1990,Z1990⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7195 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z401 u104 104),Z3761,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1264 90),Z5034,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2172,Z6684,Z2172,Z2172⟩,⟨(R Z2990 u26 26),(R Z7378 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z576,Z4056,Z576,Z576⟩,⟨Z1430,(R (R Z5345 u22 22) u86 86),Z1430,Z1430⟩,⟨(R Z2318 u47 47),(R Z6856 u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3153 127),Z7691,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,Z7842,(R u1 Z39 1)⟩,⟨(R u79 Z746 79),Z4444,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1800 100),Z6068,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2576 113),Z7109,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3585,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z984,(R (R Z4798 u22 22) u86 86),Z984,Z984⟩,⟨Z2084,Z6456,Z2084,Z2084⟩,⟨(R u63 Z2820 63),Z7234,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1323 90),Z5072,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2191,Z6738,Z2191,Z2191⟩,⟨Z3012,Z7568,Z3012,Z3012⟩⟩,⟨⟨Z607,Z4116,Z607,Z607⟩,⟨Z1479,(R (R Z5397 u22 22) u86 86),Z1479,Z1479⟩,⟨Z2358,Z6905,Z2358,Z2358⟩,⟨Z3196,Z7722,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z87,Z3417,Z87,Z87⟩,⟨(R u79 Z786 79),Z4640,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1886,Z6152,Z1886,Z1886⟩,⟨(R u116 (R u100 Z2681 100) 116),(R Z7130 u104 104),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u102 Z288 102),Z3642,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1064,Z4897,Z1064,Z1064⟩,⟨Z2136,(R Z6544 u104 104),Z2136,Z2136⟩,⟨(R u24 Z2869 24),Z7257,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R Z485 u26 26),Z3878,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1339 90),Z5181,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2238,Z6769,Z2238,Z2238⟩,⟨(R u127 Z3061 127),(R Z7614 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4190 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1533 90),Z5696,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6977,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3222,(R Z7749 u104 104),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨(R Z887 u22 22),Z4724,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1959 102),Z6216,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2712 49),(R Z7156 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3704,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4944 u22 22) u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2152,Z6608,Z2152,Z2152⟩,⟨(R u113 Z2947 113),Z7282,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z3987 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1393 u95 95),Z5293,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u100 Z2276 100),Z6824,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u116 Z3108 116),Z7655,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z689,(R (R Z4263 u22 22) u86 86),Z689,Z689⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5846,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u49 Z2524 49),Z7022,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),(R Z7777 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 (R u96 Z3299 96) 127),(R Z7819 u104 104),(R u65 Z24 65)⟩,⟨Z721,(R (R Z4312 u22 22) u86 86),Z721,Z721⟩,⟨(R u102 Z1756 102),(R Z6004 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2548 49),Z7070,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u100 Z187 100),Z3551,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z966,Z4776,Z966,Z966⟩,⟨Z2016,Z6348,Z2016,Z2016⟩,⟨Z2781,Z7217,Z2781,Z2781⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3765,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),Z5040,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2177,Z6712,Z2177,Z2177⟩,⟨(R u90 Z2995 90),Z7388,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z585,(R (R Z4060 u22 22) u86 86),Z585,Z585⟩,⟨(R u90 Z1434 90),(R (R Z5350 u22 22) u86 86),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2330,(R Z6868 u104 104),Z2330,Z2330⟩,⟨(R u127 Z3164 127),Z7699,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3370,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z751 79),Z4464,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6088,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u49 Z2610 49),Z7113,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,Z3591,Z244,Z244⟩,⟨Z1004,Z4876,Z1004,Z1004⟩,⟨Z2112,Z6472,Z2112,Z2112⟩,⟨(R u127 Z2834 127),Z7240,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1327 90),(R (R Z5080 u22 22) u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2198,Z6748,Z2198,Z2198⟩,⟨(R u63 Z3024 63),Z7577,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z613,(R (R Z4128 u22 22) u86 86),Z613,Z613⟩,⟨Z1491,(R (R Z5402 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2367,Z6911,Z2367,Z2367⟩,⟨Z3201,(R Z7734 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3434,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4656,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1897,Z6168,Z1897,Z1897⟩,⟨(R u116 (R u100 Z2685 100) 116),Z7135,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3651,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1072 u86 86),Z4914,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2140,Z6556,Z2140,Z2140⟩,⟨(R u116 Z2886 116),Z7263,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u90 Z495 90),Z3882,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1355,(R (R Z5196 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u48 Z2243 48),Z6781,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3071,Z7626,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),Z4204,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1542 96),Z5820,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6992,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3226,Z7754,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z162,Z3496,Z162,Z162⟩,⟨(R Z913 u86 86),Z4733,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1969 102),Z6236,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2731 113),Z7162,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z349,Z3718,Z349,Z349⟩,⟨(R u24 Z1189 24),(R (R Z4949 u22 22) u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2156,Z6628,Z2156,Z2156⟩,⟨(R u113 Z2956 113),Z7288,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4004,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1404,Z5301,Z1404,Z1404⟩,⟨(R u100 Z2283 100),Z6829,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u116 Z3114 116),Z7662,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z694,(R (R Z4282 u22 22) u86 86),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5856,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2528 113),Z7030,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z7783,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3265 63),(R Z7798 u104 104),(R u1 Z6 1)⟩,⟨Z704,(R (R Z4292 u22 22) u86 86),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5956,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2533 113),Z7044,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3505,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z937,Z4749,Z937,Z937⟩,⟨(R (R u102 Z1976 102) u104 104),Z6264,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2743 113),Z7172,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z366,Z3735,Z366,Z366⟩,⟨(R (R u24 (R Z1206 u22 22) 24) u32 32),Z4983,(R (R u24 (R Z1206 u22 22) 24) u32 32),(R (R u24 (R Z1206 u22 22) 24) u32 32)⟩,⟨Z2165,(R Z6652 u104 104),Z2165,Z2165⟩,⟨Z2968,Z7338,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z551 79),Z4032,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1422 90),(R (R Z5321 u22 22) u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2300,Z6837,Z2300,Z2300⟩,⟨(R u63 Z3125 63),(R Z7671 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,(R Z7826 u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z731 15),Z4348,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),Z6028,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7097,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u1 Z201 1),Z3561,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z972,(R (R Z4787 u22 22) u86 86),Z972,Z972⟩,⟨Z2029,Z6420,Z2029,Z2029⟩,⟨(R u102 Z2793 102),Z7226,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3811,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1316 90),Z5046,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2182,Z6721,Z2182,Z2182⟩,⟨(R u90 Z3004 90),Z7429,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z593,Z4096,Z593,Z593⟩,⟨(R u96 Z1439 96),(R (R Z5361 u22 22) u86 86),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2347,Z6884,Z2347,Z2347⟩,⟨Z3182,Z7711,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z759 15),Z4496,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6124,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u113 Z2633 113),Z7120,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3620,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u116 Z1012 116),Z4884,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2121,Z6497,Z2121,Z2121⟩,⟨(R u127 Z2847 127),Z7248,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z470,Z3863,Z470,Z470⟩,⟨(R u90 Z1332 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2212 u47 47),Z6756,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3042,Z7591,Z3042,Z3042⟩⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,⟨(R Z1499 u95 95),(R (R Z5415 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u102 Z2383 102),Z6959,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3212,Z7740,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4684,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1906 102),Z6192,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z7146,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩⟩,⟨⟨(R u15 Z318 15),Z3684,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1132 24),Z4930,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2145,Z6580,Z2145,Z2145⟩,⟨(R u49 Z2921 49),Z7271,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z3910 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1376,(R (R Z5205 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u48 Z2254 48),Z6817,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3094,(R Z7645 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z669,Z4248,Z669,Z669⟩,⟨(R u96 Z1644 96),Z5826,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u49 Z2509 49),(R Z7009 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),Z7762,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 (R u48 Z3270 48) 63),Z7803,(R u1 Z12 1)⟩,⟨Z711,(R (R Z4303 u22 22) u86 86),Z711,Z711⟩,⟨(R (R Z1735 u36 36) u38 38),Z5980,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2537 113),Z7049,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3521,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z949,Z4760,Z949,Z949⟩,⟨Z1983,Z6280,Z1983,Z1983⟩,⟨Z2753,Z7184,Z2753,Z2753⟩⟩,⟨⟨Z380,Z3758,Z380,Z380⟩,⟨(R Z1259 u26 26),Z5000,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2169,Z6669,Z2169,Z2169⟩,⟨Z2986,Z7361,Z2986,Z2986⟩⟩,⟨⟨Z565,Z4046,Z565,Z565⟩,⟨(R u96 Z1426 96),(R (R Z5326 u22 22) u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2313,Z6846,Z2313,Z2313⟩,⟨(R u63 Z3140 63),Z7684,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,Z7833,(R u1 Z36 1)⟩,⟨(R u79 Z742 79),Z4368,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1797 100),Z6052,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2573 113),Z7106,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3579,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z978,(R (R Z4794 u22 22) u86 86),Z978,Z978⟩,⟨(R u48 Z2050 48),Z6444,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u63 Z2811 63),(R Z7231 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3823,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1320 90),Z5056,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2187,Z6731,Z2187,Z2187⟩,⟨(R u90 Z3009 90),(R Z7470 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z604,Z4110,Z604,Z604⟩,⟨Z1470,(R (R Z5394 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u48 Z2352 48),Z6896,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3190,(R Z7716 u104 104),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3412,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4624,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6140,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u116 Z2678 116),Z7127,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u102 Z277 102),Z3637,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1046 u22 22),Z4891,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2133,Z6536,Z2133,Z2133⟩,⟨Z2855,Z7252,Z2855,Z2855⟩⟩,⟨⟨(R Z482 u26 26),Z3874,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1336 90),Z5173,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2229,Z6762,Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z7611,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4184,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 Z1529 96),Z5507,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2393,Z6972,Z2393,Z2393⟩,⟨Z3218,Z7744,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z864,Z4704,Z864,Z864⟩,⟨(R u102 Z1956 102),(R Z6208 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2701 49),(R Z7152 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3697,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1171,(R (R Z4937 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2149,Z6597,Z2149,Z2149⟩,⟨(R u113 Z2940 113),(R Z7276 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z512,Z3984,Z512,Z512⟩,⟨(R Z1389 u95 95),Z5286,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2266 u36 36),Z6821,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u116 Z3099 116),Z7650,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z679,(R (R Z4256 u22 22) u86 86),Z679,Z679⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5841,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u49 Z2515 49),(R Z7018 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),Z7770,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u96 Z3294 96) 127),Z7811,(R u65 Z21 65)⟩,⟨Z717,(R (R Z4307 u22 22) u86 86),Z717,Z717⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5992,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2541,Z7058,Z2541,Z2541⟩⟩,⟨⟨(R u100 Z183 100),Z3545,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z961,Z4766,Z961,Z961⟩,⟨(R Z2001 u47 47),Z6312,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7197,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3762,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1265 90),Z5036,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2173,Z6688,Z2173,Z2173⟩,⟨(R Z2991 u26 26),(R Z7379 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z579,(R (R Z4057 u22 22) u86 86),Z579,Z579⟩,⟨(R u96 (R u90 Z1431 90) 96),(R (R Z5346 u22 22) u86 86),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R Z2319 u47 47),(R Z6864 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3154 127),Z7693,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3355,Z7844,(R u1 Z40 1)⟩,⟨(R u79 Z747 79),Z4448,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z6076 u104 104),Z1809,Z1809⟩,⟨(R u113 Z2577 113),Z7110,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3586,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z987 24),Z4812,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2107,Z6460,Z2107,Z2107⟩,⟨(R u63 Z2823 63),Z7236,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1324 90),(R (R Z5073 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2192,(R Z6741 u104 104),Z2192,Z2192⟩,⟨Z3018,Z7569,Z3018,Z3018⟩⟩,⟨⟨Z608,Z4120,Z608,Z608⟩,⟨Z1480,(R (R Z5398 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u48 Z2360 48),Z6906,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3197,Z7723,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3418,Z88,Z88⟩,⟨(R u96 (R u79 Z787 79) 96),Z4644,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1893 u38 38),Z6153,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 Z2682 116),Z7131,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u102 Z291 102),Z3644,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1069,Z4901,Z1069,Z1069⟩,⟨Z2137,Z6545,Z2137,Z2137⟩,⟨(R u24 Z2874 24),(R Z7258 u104 104),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u90 Z488 90),Z3879,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1340 90),Z5186,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2240,(R Z6772 u104 104),Z2240,Z2240⟩,⟨(R u127 Z3062 127),(R Z7616 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4191 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,Z5700,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6981,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3223,(R Z7750 u104 104),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z146,Z3491,Z146,Z146⟩,⟨(R (R Z889 u22 22) u26 26),Z4726,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1960 102),Z6220,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2717 49),(R Z7157 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3710,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4945 u22 22) u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2153,Z6612,Z2153,Z2153⟩,⟨(R u113 Z2952 113),Z7283,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z3988 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,Z5295,Z1394,Z1394⟩,⟨(R u100 Z2277 100),Z6825,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u116 Z3111 116),Z7658,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z690,(R (R Z4264 u22 22) u86 86),Z690,Z690⟩,⟨Z1659,Z5852,Z1659,Z1659⟩,⟨(R u113 Z2525 113),Z7026,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R Z7778 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R Z7821 u104 104),(R u65 Z25 65)⟩,⟨Z722,Z4320,Z722,Z722⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z7072,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z188,Z3553,Z188,Z188⟩,⟨Z967,Z4781,Z967,Z967⟩,⟨(R Z2024 u104 104),Z6404,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u102 Z2782 102),Z7218,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z406,Z3769,Z406,Z406⟩,⟨Z1277,Z5041,Z1277,Z1277⟩,⟨Z2178,Z6713,Z2178,Z2178⟩,⟨Z2997,Z7393,Z2997,Z2997⟩⟩,⟨⟨Z587,Z4064,Z587,Z587⟩,⟨(R u90 Z1435 90),(R (R Z5351 u22 22) u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2342,Z6873,Z2342,Z2342⟩,⟨(R u127 Z3165 127),Z7704,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z753 79),Z4468,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),Z6100,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7114,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z247,Z3593,Z247,Z247⟩,⟨(R u116 Z1005 116),Z4877,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2113,Z6476,Z2113,Z2113⟩,⟨(R u127 Z2837 127),(R Z7241 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z455,Z3855,Z455,Z455⟩,⟨(R u90 Z1328 90),(R (R Z5081 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2203,Z6752,Z2203,Z2203⟩,⟨(R u63 Z3025 63),(R Z7581 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z614,Z4132,Z614,Z614⟩,⟨(R Z1494 u95 95),(R (R Z5405 u22 22) u86 86),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R Z2373 u38 38),Z6912,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3203,Z7735,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3437,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4664,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1899 102),Z6172,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z7136,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3661,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),Z4915,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2141,Z6564,Z2141,Z2141⟩,⟨(R u116 Z2896 116),Z7264,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u90 Z497 90),Z3883,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1364,(R (R Z5200 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2246,Z6783,Z2246,Z2246⟩,⟨Z3075,Z7629,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z657 79),Z4224,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1545 90),Z5821,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6994 u104 104),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3227,Z7755,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3498,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z917,(R (R Z4735 u22 22) u86 86),Z917,Z917⟩,⟨(R u102 Z1970 102),Z6244,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2732 113),Z7163,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z353,Z3719,Z353,Z353⟩,⟨(R u24 Z1192 24),(R (R Z4950 u22 22) u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2157,(R Z6632 u104 104),Z2157,Z2157⟩,⟨(R u113 Z2958 113),Z7292,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4017,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1414,(R (R Z5314 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2284,Z6831,Z2284,Z2284⟩,⟨(R u116 Z3115 116),Z7666,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z695,(R (R Z4284 u22 22) u86 86),Z695,Z695⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5860,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2529 113),Z7037,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),Z7786,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35938 ok35938)
