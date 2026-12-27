import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s28994 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 990899677946413124) (lf 90117)) (node (lf 15100813469) (lf 7379535384781250838556) (lf 15100813469) (lf 15100813469)) (node (lf 1646791) (lf 1135009369000935482) (lf 1646791) (lf 1646791)) (node (lf 16175194319) (lf 6789167505832317108232) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 107212853379100) (lf 11476770955) (lf 11476770955)) (node (lf 15906218125) (lf 837769590141796392) (lf 15906218125) (lf 15906218125)) (node (lf 51132995625029) (lf 136355548954736) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583224) (lf 8707664920497642422284) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3422724115) (lf 963883583041880142) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 7084387488397454164012) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861204) (lf 1062926485121916940) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445859000902036996286) (lf 7748515297854340235284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 9150485859658302554128) (lf 14698127515) (lf 14698127515)) (node (lf 33538661785629) (lf 8264979113515059462196) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577798375) (lf 127558315704388) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 97864319991858) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1062977069502005330) (lf 1089541)) (node (lf 125356406571140) (lf 9150485866255372320796) (lf 125356406571140) (lf 125356406571140)) (node (lf 12175256455500754599946) (lf 136352327729216) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974511) (lf 7305739390291907379208) (lf 1974511) (lf 1974511))) (node (node (lf 9887652997286160605188) (lf 138551552344104) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16174669997) (lf 105558753935400) (lf 16174669997) (lf 16174669997)) (node (lf 14430134471) (lf 8855446079352376918102) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 909804098328018956) (lf 16980599019) (lf 16980599019))) (node (node (lf 46731190509587) (lf 6862891436130552741904) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558581) (lf 9150485875051465343020) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 105013293514772) (lf 778331) (lf 778331)) (node (lf 17249018097) (lf 1044928583178731558) (lf 17249018097) (lf 17249018097))) (node (node (lf 85835946946058649289785356) (lf 774704900767809564) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 119858847760436) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425608) (lf 990902975072010314) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473719) (lf 990893079265771576) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 3342709) (lf 1105927) (lf 1105927)) (node (lf 162730472685576) (lf 8265105201110486532124) (lf 162730472685576) (lf 162730472685576)) (node (lf 16040714443) (lf 136352864600136) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 1044942874816839688) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 981891933230809140) (lf 9731956875) (lf 9731956875)) (node (lf 63225878437907) (lf 16107044904) (lf 63225878437907) (lf 63225878437907)) (node (lf 136354475983048) (lf 945830694914506760) (lf 136354475983048) (lf 136354475983048)) (node (lf 114852675792889672658419804) (lf 765693304540315668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838659603) (lf 963849490866176016) (lf 5838659603) (lf 5838659603)) (node (lf 136902151184565) (lf 9150593961442522431532) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843361) (lf 127556168007722) (lf 1843361) (lf 1843361)) (node (lf 3227913) (lf 1062977066549215270) (lf 3227913) (lf 3227913))) (node (node (lf 990878240020267148) (lf 6862963500321660567580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 9150449851752004452406) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 120954064437311) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178821) (lf 1062977067757174840) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293831) (lf 3539325) (lf 22541129293831) (lf 22541129293831)) (node (lf 1053944579064430763) (lf 11543085096) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 131956429406408) (lf 14630469716) (lf 131956429406408) (lf 131956429406408)) (node (lf 8121147479) (lf 6789068428839538032652) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224996691971784712) (lf 12885426211) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1482805) (lf 6715425585324827770924) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675210) (lf 801717705861644300) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007727) (lf 7231952420594004721684) (lf 1007727) (lf 1007727))) (node (node (lf 12416360585) (lf 7084360451406527102992) (lf 12416360585) (lf 12416360585)) (node (lf 9224227823600260169882) (lf 9298059828740921819182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1089999768121016514) (lf 108858027065404) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3440925) (lf 1044942877098541098) (lf 3440925) (lf 3440925))) (node (node (lf 1564827) (lf 98966515908636) (lf 1564827) (lf 1564827)) (node (lf 47834058006599) (lf 9298276005921082507318) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104127590573) (lf 8117197971152999383048) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342667) (lf 127557442355260) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293533) (lf 7748542346939895201862) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 8855274910680699322396) (lf 12953329809) (lf 12953329809)) (node (lf 13490512009) (lf 9298239979323086733370) (lf 13490512009) (lf 13490512009)) (node (lf 16040714415) (lf 8707628889501600137224) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 94562496643112) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 100061195714600) (lf 61026049810471) (lf 61026049810471)) (node (lf 46734814781461) (lf 1008919572671791182) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456441) (lf 1044936278015410188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570453523) (lf 1135020368882270286) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 8264979109117012951084) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441811996) (lf 860288693830090772) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658067553) (lf 8117459186528457113620) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 123154966773776) (lf 14698111115) (lf 14698111115)) (node (lf 95509714830349899919687724) (lf 864790090139303988) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16040911015) (lf 107759924928580) (lf 16040911015) (lf 16040911015)) (node (lf 3506479) (lf 1044943977147056178) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 129757942284396) (lf 1409392645)) (node (lf 56628540137479) (lf 117658213859356) (lf 56628540137479) (lf 56628540137479)) (node (lf 129207314800843) (lf 1116998268757901376) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974509) (lf 1044936277746974728) (lf 1974509) (lf 1974509))) (node (node (lf 95118293082253) (lf 878300895061114926) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953428113) (lf 13422362664) (lf 12953428113) (lf 12953428113)) (node (lf 14430036119) (lf 9298167939321234718810) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 1044956069225005068) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981059645553156114) (lf 702640712344371216) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 66524816023607) (lf 117659287601196) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 105014501015590) (lf 1827035) (lf 1827035)) (node (lf 17248821441) (lf 828753594928267302) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663780156267462668) (lf 837755296490520604) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705601592) (lf 138550545711156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 1062960569982378058) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 7748515317645549535288) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3424633) (lf 4765048839) (lf 4765048839)) (node (lf 32438747504683) (lf 9298140883638609985564) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714383) (lf 1135017065582329928) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867093) (lf 1044946173351772168) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745222795) (lf 13087719478) (lf 11745222795) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 136347495596072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357961290) (lf 127552476405768) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067180253) (lf 8707628896098669903892) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237127) (lf 6641602564839673528336) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 98967723868206) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 990889780932476978) (lf 942187) (lf 942187)) (node (lf 3260685) (lf 1044932981493743658) (lf 3260685) (lf 3260685))) (node (node (lf 270351) (lf 774704903452196892) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 9298059833138968330294) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 129757943160940) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 909834881834975292) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205152082650513412) (lf 3539327) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1417261) (lf 1135001672419213352) (lf 1417261) (lf 1417261)) (node (lf 1080987069697294480) (lf 16912449620) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712130803) (lf 7748299120674179547148) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956877) (lf 109964249694280) (lf 9731956877) (lf 9731956877)) (node (lf 33538661834773) (lf 98967589650476) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956382669815962) (lf 882810539720867852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 1044936278552281108) (lf 2105591) (lf 2105591))) (node (node (lf 1319049) (lf 9297969740255699828752) (lf 1319049) (lf 1319049)) (node (lf 68723839311931) (lf 131953073193006) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 15570821180) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 945849388021465130) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 8043591149838238384156) (lf 1826967) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 8265006138411358617658) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399415980) (lf 6567707497755597504520) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3490127) (lf 129757942218812) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 990900777458040902) (lf 1597573)) (node (lf 417827) (lf 105563585773596) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 9150485886046581620800) (lf 15638012101) (lf 15638012101)) (node (lf 202317723713644) (lf 7231925392399170682888) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1155085) (lf 107214866432040) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 864793387331960872) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045589) (lf 9298239990318203011150) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018041) (lf 127552744554508) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161191059) (lf 1135024766928781398) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 909808494965243924) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 8117513229723985657876) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 963849490866536464) (lf 15944730714125) (lf 15944730714125)) (node (lf 532543) (lf 9298023803242437673012) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 990900776048754758) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277107) (lf 990889782341763122) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 136349911810076) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 9298167925027583557696) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 945830694041911304) (lf 1990771) (lf 1990771))) (node (node (lf 774698310208405636) (lf 927848737299611694) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105564794618000) (lf 1080973869248479272) (lf 105564794618000) (lf 105564794618000)) (node (lf 1843415) (lf 9298276029010826690656) (lf 1843415) (lf 1843415)) (node (lf 9298289549712696230074) (lf 127552745013260) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312403) (lf 8855139796094808195088) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119913) (lf 138550008840236) (lf 66524279119913) (lf 66524279119913)) (node (lf 1585337444088922204) (lf 1004423674323501094) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3219847) (lf 91267250225190) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 85767544438812) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 7084387493895012302902) (lf 12953526433) (lf 12953526433)) (node (lf 16846266603) (lf 127557443248210) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 1044943977549709368) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 90067113590792198824411146) (lf 9150666010240467468316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893181585) (lf 9298276015816687157320) (lf 13893181585) (lf 13893181585)) (node (lf 68727329169461) (lf 945830696323792904) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892968591) (lf 1080971125167358006) (lf 13892968591) (lf 13892968591)) (node (lf 102816485367955) (lf 1080987063388209192) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733439131) (lf 74774576095240) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754468946140) (lf 7231925398996240449556) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12282159239) (lf 774698306382430224) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 7084387489496965791790) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 105015306780722) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1044936280028676138) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 9297933718055750565916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 138550679928886) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788191944845590572) (lf 129750157590623) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3227975) (lf 1062957271447273532) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900799099506311300) (lf 13087408144) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59927477723149) (lf 1135002771930857512) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 136353804124246) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 1044926382410612748) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940489) (lf 1597524) (lf 9731940489) (lf 9731940489)) (node (lf 64325524332597) (lf 8264952087519248678956) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555816989) (lf 945860934504169484) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 891794094777925652) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 7379562399781945344016) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 7379517383576880857140) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676933) (lf 909834889686761540) (lf 15906676933) (lf 15906676933)) (node (lf 3424553) (lf 1062942978333311018) (lf 3424553) (lf 3424553))) (node (node (lf 4362346525) (lf 7084369465202851627036) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 900822185693216826) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584211051) (lf 7305577260705321746440) (lf 7584211051) (lf 7584211051)) (node (lf 3424597) (lf 7748524331441874059332) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 990902976481296458) (lf 1204363)) (node (lf 12081004676) (lf 9298023790048298139676) (lf 12081004676) (lf 12081004676)) (node (lf 15638012041) (lf 117660629778496) (lf 15638012041) (lf 15638012041)) (node (lf 132507192107241) (lf 8707664918298619166728) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887580933094851559428) (lf 117660831105064) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452263) (lf 1116994970222805032) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672326) (lf 1080987063388209236) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615707) (lf 1044942875085275148) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161240211) (lf 1117015865977405536) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 9298023798844391161900) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 127556167827476) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050873) (lf 990873289667346452) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 9298167898639304491024) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 8855337974269622157364) (lf 1581247) (lf 1581247)) (node (lf 136904835899593) (lf 127558315720774) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473717) (lf 882806686598266936) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3178869) (lf 13221601413) (lf 13221601413)) (node (lf 126456052375686) (lf 1008892084881096732) (lf 126456052375686) (lf 126456052375686)) (node (lf 61028197556295) (lf 117661166649416) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 74774575808520) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 878304193998700596) (lf 1171471) (lf 1171471)) (node (lf 131954281644176) (lf 688168) (lf 131954281644176) (lf 131954281644176)) (node (lf 16711950537) (lf 666607518017028104) (lf 16711950537) (lf 16711950537)) (node (lf 68727329366109) (lf 7748380189865518874644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147990677) (lf 837748699420753936) (lf 12147990677) (lf 12147990677)) (node (lf 136901614297269) (lf 1116987273641623596) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585337444088922144) (lf 105014501474342) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 882796794214907942) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 1134992876326158364) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 7379562420672666271798) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 127558113550428) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 945857084602859576) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 129204361732267) (lf 819749693805658152) (lf 129204361732267) (lf 129204361732267)) (node (lf 16175079625) (lf 123159127523406) (lf 16175079625) (lf 16175079625)) (node (lf 112434676543674628493180980) (lf 127552476577800) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143082815497) (lf 927848738104918074) (lf 18143082815497) (lf 18143082815497)) (node (lf 1089973376620331187) (lf 1135043453861691432) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 138003407855819) (lf 747674510333100044) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 8117369114535909539860) (lf 1056891) (lf 1056891))) (node (node (lf 12416376969) (lf 9297933711458680799248) (lf 12416376969) (lf 12416376969)) (node (lf 855786745484361882) (lf 9298023799943902789678) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892547) (lf 127556168122424) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 127554757820458) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 783712102706954268) (lf 1564833) (lf 1564833)) (node (lf 109964384813188) (lf 1135007169977679926) (lf 109964384813188) (lf 109964384813188)) (node (lf 139104127639725) (lf 630578718649188360) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457353) (lf 108859436351548) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2885902347) (lf 878300893853155356) (lf 2885902347) (lf 2885902347)) (node (lf 15906218155) (lf 12080021544) (lf 15906218155) (lf 15906218155)) (node (lf 981902380672499858) (lf 138553095848026) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 765688910251900940) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 16107724912) (lf 1187977) (lf 1187977)) (node (lf 12416622771) (lf 819749695819005996) (lf 12416622771) (lf 12416622771)) (node (lf 68725987057749) (lf 127556167761932) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 127553281425428) (lf 2023663) (lf 2023663))) (node (node (lf 6107389979) (lf 109960827043856) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311925) (lf 7084387492795500675124) (lf 68723839311925) (lf 68723839311925)) (node (lf 7986798663) (lf 990899676537126980) (lf 7986798663) (lf 7986798663)) (node (lf 3162411) (lf 882803388063383602) (lf 3162411) (lf 3162411))) (node (node (lf 6510092321) (lf 8264961085922410414108) (lf 6510092321) (lf 6510092321)) (node (lf 1646665) (lf 123157785346106) (lf 1646665) (lf 1646665)) (node (lf 7449927727) (lf 8707529810309797806088) (lf 7449927727) (lf 7449927727)) (node (lf 3490135) (lf 1044950575424880708) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 1062977068562481220) (lf 155653)) (node (lf 1319057) (lf 102265050841116) (lf 1319057) (lf 1319057)) (node (lf 15638012103) (lf 8265123232001670463546) (lf 15638012103) (lf 15638012103)) (node (lf 16175194287) (lf 7231889363602151653384) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 1008913529384468508) (lf 13624254603) (lf 13624254603)) (node (lf 15906218125) (lf 864791188308672552) (lf 15906218125) (lf 15906218125)) (node (lf 64327672045651) (lf 138554572243056) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693423836756623416) (lf 801717707270930444) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5570207763) (lf 981897981551394894) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 7379535393577343860780) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839366271999406669852) (lf 105012756643852) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105473) (lf 8117450179329202356244) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 9664364560) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 9297996781644673400884) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257863) (lf 1062957277017636932) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 8117450195821876772914) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3244397) (lf 127557442633810) (lf 872488965)) (node (lf 1368103) (lf 9298059818845317169180) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 138551351017536) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177961) (lf 7453313342881852227592) (lf 16175177961) (lf 16175177961))) (node (node (lf 86321394720907) (lf 11543085091) (lf 86321394720907) (lf 86321394720907)) (node (lf 12953444497) (lf 1008911876090232872) (lf 12953444497) (lf 12953444497)) (node (lf 16577650899) (lf 9298276023513268551766) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 8117513225325939146764) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 7084252365015470014480) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 9298059827641410191404) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 860280998456541222) (lf 778327) (lf 778327)) (node (lf 17249018049) (lf 8707628905994274553894) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127537679366701088780) (lf 783712100156768284) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222010401) (lf 123157382692916) (lf 35738222010401) (lf 35738222010401)) (node (lf 1117024664621465800) (lf 1004423676739420234) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359035) (lf 127555697344568) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 1333096278779019272) (lf 9150548916650155622428) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13893197967) (lf 138551887888456) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 8707745983091911983112) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 1135014320561684532) (lf 9731956871) (lf 9731956871)) (node (lf 92484965266054652776169490) (lf 16643981352) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1794139) (lf 990866691188293640) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 7231889370199221420052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838659591) (lf 981863889644093456) (lf 5838659591) (lf 5838659591)) (node (lf 16711622837) (lf 9298167914032467279916) (lf 16711622837) (lf 16711622837)) (node (lf 843877) (lf 1062942977796333610) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 127554489843750) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489035404) (lf 7084324429206577840156) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1614019) (lf 9298023804341949300790) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 122610311397468) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 127555697803320) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053937981860438154) (lf 94563637493800) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 123159128375440) (lf 15033172052) (lf 123159128375440) (lf 123159128375440)) (node (lf 8121147447) (lf 666609714691473420) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971768328) (lf 12885450816) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33538930286643) (lf 6862999537914772619308) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191345281055680184474) (lf 828739303625916428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974959) (lf 7305739396888977145876) (lf 974959) (lf 974959))) (node (node (lf 1220745) (lf 7379508356586416799760) (lf 1220745) (lf 1220745)) (node (lf 35738222026805) (lf 11677630510) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 115455096930364) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 8707746001783609655338) (lf 3473693) (lf 3473693))) (node (node (lf 1826971) (lf 7600869292068403839004) (lf 1826971) (lf 1826971)) (node (lf 56630151028807) (lf 7379562422871689527354) (lf 56630151028807) (lf 56630151028807)) (node (lf 1135039063399416036) (lf 1044912088490803208) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359055) (lf 115456506216508) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 8117513257211776352326) (lf 1106053)) (node (lf 15101075617) (lf 9150422815860589019164) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147913) (lf 9298276008120105762874) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855513644349823500462) (lf 765686711228645384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 107214061027368) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 1008906378532012072) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135158293) (lf 1135020364117213262) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130745) (lf 8707691942095406694412) (lf 16712130745) (lf 16712130745))) (node (node (lf 10134659219) (lf 123158389325908) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 9150422824656682041388) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 882810540257738772) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 1044943975133790228) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 136349106503696) (lf 14698373275) (lf 14698373275)) (node (lf 95509714816837451367415836) (lf 7896071253637961613364) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16577781959) (lf 909835982755938374) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 891810590539431986) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 119857237147676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509461643) (lf 1135012667535818816) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952553) (lf 8707691939896383438856) (lf 17248952553) (lf 17248952553))) (node (node (lf 95118293049477) (lf 878301994572759086) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174817453) (lf 109956800512040) (lf 16174817453) (lf 16174817453)) (node (lf 135804116066455) (lf 9298276025712291807322) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 8707854071681992327180) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981059645083369476) (lf 7895909104260166680592) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 123156845821996) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 882810541465698342) (lf 1827031) (lf 1827031)) (node (lf 9482761497348356702400) (lf 882796790993616934) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 85837127663781805736230924) (lf 864776894657396764) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 9298086853637220974644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 111058459811914) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 8117450199120411656248) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 25841543503883) (lf 8855446047466539712540) (lf 25841543503883) (lf 25841543503883)) (node (lf 8781650092016033906830) (lf 8265123239698251857992) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 8707773004689676255240) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706443) (lf 927848737836482614) (lf 13892706443) (lf 13892706443)) (node (lf 102816619602099) (lf 138546787287080) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357961242) (lf 127558315212808) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224653533) (lf 765693308298412052) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1499287) (lf 6715389541134645952528) (lf 1499287) (lf 1499287)) (node (lf 33539064487979) (lf 9297969756748374245422) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 1004423675128807474) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 8707664936990316838954) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 8043555121041219354652) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 12214501430) (lf 1613893) (lf 1613893)) (node (lf 110016824881924623630630956) (lf 15570821236) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3342661) (lf 945863679390810172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9731907719) (lf 1597475) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898317) (lf 819750793317302312) (lf 33538124898317) (lf 33538124898317)) (node (lf 131956429357200) (lf 119861129461846) (lf 131956429357200) (lf 131956429357200)) (node (lf 16712130791) (lf 1044916486805815308) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187983) (lf 1008916280780783688) (lf 1187983) (lf 1187983)) (node (lf 64325524299827) (lf 7600869300864496861228) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810525) (lf 882782499154460684) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 8707691946493453205524) (lf 2105583) (lf 2105583))) (node (node (lf 1515681) (lf 9297978747454954586128) (lf 1515681) (lf 1515681)) (node (lf 33539064504349) (lf 136351119769646) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906709733) (lf 15571083324) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 990885384295252010) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 8264952078723155656732) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 9150449853951027707962) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598572) (lf 6789068426640514777096) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3162451) (lf 15570206780) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1062977068696698950) (lf 1138823)) (node (lf 12148121733) (lf 864776895999770652) (lf 12148121733) (lf 12148121733)) (node (lf 128106595131529) (lf 9298059838636526469184) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657395039200723052) (lf 7748434226463977652232) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944059559947) (lf 109964249595944) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745452175) (lf 900822184887795752) (lf 11745452175) (lf 11745452175)) (node (lf 64327135043605) (lf 1008923970718318676) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712016057) (lf 1062926485121630220) (lf 16712016057) (lf 16712016057))) (node (node (lf 12013723795) (lf 1008926176385433690) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 864785692092792876) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553499295962) (lf 945837291984273428) (lf 138553499295962) (lf 138553499295962)) (node (lf 8657969249) (lf 1044950572203655188) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537051025421) (lf 9298122862643030704144) (lf 33537051025421) (lf 33537051025421)) (node (lf 516155) (lf 109963242962996) (lf 516155) (lf 516155)) (node (lf 136905372803303) (lf 1004423676470984774) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309875) (lf 1062977067354521650) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 100067236438150) (lf 138548935098396) (lf 100067236438150) (lf 100067236438150)) (node (lf 1053962173196812426) (lf 9298276011418640646208) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 990866690986704904) (lf 7852679251) (lf 7852679251))) (node (node (lf 774704907479523466) (lf 1008913530592428078) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131954281660588) (lf 1117002666804314152) (lf 131954281660588) (lf 131954281660588)) (node (lf 16711868617) (lf 9298276037806919712880) (lf 16711868617) (lf 16711868617)) (node (lf 2072701) (lf 1062926485658894348) (lf 2072701) (lf 2072701))) (node (node (lf 12147925139) (lf 9297861653864642740240) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023593) (lf 927836086876094508) (lf 66524816023593) (lf 66524816023593)) (node (lf 1585320401457348640) (lf 127556167974950) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227907) (lf 7748515307749944885286) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682645) (lf 963856087935942684) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248559289) (lf 102266795671606) (lf 17248559289) (lf 17248559289)) (node (lf 15906726091) (lf 127558315819090) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 1044946176572997688) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 9298239962830412316700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079631) (lf 13825114190) (lf 16175079631) (lf 16175079631)) (node (lf 112434676557187077582389332) (lf 1044956068956569608) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7600842263877932630150) (lf 1135014320695902262) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213615283) (lf 1117015860944044072) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139083) (lf 860268902083624972) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606910172) (lf 7305712375291212873748) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429642887) (lf 7895981161854204739600) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109995) (lf 102266258800686) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 105015708975160) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 8707691958588081111082) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 6641611578635998052380) (lf 1319067) (lf 1319067)) (node (lf 97926681115941660810297348) (lf 1008906378532257846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788193594314358828) (lf 5460866824533992112136) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3260743) (lf 107759924707388) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 107212853018652) (lf 1138699) (lf 1138699)) (node (lf 1351112876580225036) (lf 819754091852234792) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 102158438002440724053245970) (lf 138552827412566) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 8707610877302113878028) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 14362894422) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864341) (lf 9297969755648862617644) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605909) (lf 945832893937762316) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 909808493555843092) (lf 2056431) (lf 2056431))) (node (node (lf 3959660571) (lf 105562780467216) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 100067638165556) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941733) (lf 909834883244310596) (lf 1941733) (lf 1941733)) (node (lf 3457321) (lf 828760191998033970) (lf 3457321) (lf 3457321))) (node (node (lf 6509830173) (lf 7379517370382741323804) (lf 6509830173) (lf 6509830173)) (node (lf 8486430125394151096454) (lf 8265042167208377647162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 7748299118475156291592) (lf 7584211047) (lf 7584211047)) (node (lf 3359063) (lf 8117477227315245695044) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1062960570519355466) (lf 1597579)) (node (lf 15302295724) (lf 109961632350236) (lf 15302295724) (lf 15302295724)) (node (lf 15638012041) (lf 119859653066816) (lf 15638012041) (lf 15638012041)) (node (lf 16175194349) (lf 801715508247674888) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887652990688889487364) (lf 119859854393384) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 1135009369000722472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12617996332616565440534) (lf 1117015860944044116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615675) (lf 882782500563746828) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161436819) (lf 1117024662070427760) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 109962706092076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944732) (lf 127553281712148) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050865) (lf 1062977065341255700) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 9150666003643397701648) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 9298059832039456702516) (lf 1564859) (lf 1564859)) (node (lf 9150666052579048063176) (lf 1062958370959122502) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506485) (lf 891813885987225656) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1220741) (lf 3228021) (lf 1220741) (lf 1220741)) (node (lf 1035927981531652230) (lf 1080949679992766492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12322920488879339945998) (lf 119860189937736) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 7453367386077380771848) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 900827139937992756) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 14362001448) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 882810539452432392) (lf 1843401) (lf 1843401)) (node (lf 68727329366077) (lf 1044926382947483668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12147925125) (lf 864770297587630096) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 1135001672419541036) (lf 12953526455) (lf 12953526455)) (node (lf 1843421) (lf 882810541734133802) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 1044943976341749798) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 6420241642551826022428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 105565330604086) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 127558315901020) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 1044956072177795128) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 102815948431499) (lf 837764092583575592) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101141137) (lf 136353267253326) (lf 15101141137) (lf 15101141137)) (node (lf 2023543) (lf 1062924286635638792) (lf 2023543) (lf 2023543))) (node (node (lf 10035172900632860393480) (lf 963877535123947578) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089971177462849682) (lf 6641611587432091074604) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 120410684874907) (lf 860280996711710732) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 1044932980017348628) (lf 1056887) (lf 1056887))) (node (node (lf 1237129) (lf 7379481334988652527632) (lf 1237129) (lf 1237129)) (node (lf 1126004372998078634) (lf 109962840309806) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 127558315606072) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 93466273480746) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 6862999529118679597084) (lf 1826977) (lf 1826977)) (node (lf 1026930679425286276) (lf 9150593966940080570422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091621) (lf 7231754255613330292744) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162443) (lf 127556905418812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5033517067) (lf 878301993364799516) (lf 5033517067) (lf 5033517067)) (node (lf 11611234445) (lf 98961684070440) (lf 11611234445) (lf 11611234445)) (node (lf 1089988771729391762) (lf 131956428636256) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1693423836756623476) (lf 801717703512834060) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1319057) (lf 16644595832) (lf 1319057) (lf 1319057)) (node (lf 12148170901) (lf 8264961094718503436332) (lf 12148170901) (lf 12148170901)) (node (lf 53332555767837) (lf 127552744841228) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 1062930883168141332) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 900799095949033488) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 7379535397975390371892) (lf 35738221912093) (lf 35738221912093)) (node (lf 7986798631) (lf 1004423676336767044) (lf 7986798631) (lf 7986798631)) (node (lf 3195179) (lf 891810587452342322) (lf 3195179) (lf 3195179))) (node (node (lf 1319069) (lf 9150404801462079504412) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 131953878499386) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449731119) (lf 666607519426314248) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 945863681672626244) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155655) (lf 3244381) (lf 127556503109700) (lf 155655)) (node (lf 1581217) (lf 837755298235498524) (lf 1581217) (lf 1581217)) (node (lf 13490512009) (lf 8855446063959214129210) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 8117333079141820743688) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 1080971123422527516) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 900819985864507432) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 138555109113976) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693423836756607032) (lf 828739301277106188) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 3422740499) (lf 1008919579315667022) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508519) (lf 102266124582956) (lf 65424767508519) (lf 65424767508519)) (node (lf 105181121531399715726983196) (lf 76973599350796) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067577) (lf 1044942875622146068) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 117657408552976) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 7379562419573154644020) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 1062957271447494724) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 1044942877635412018) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3260781) (lf 127558113722460) (lf 1409359877)) (node (lf 30239724216359) (lf 113260167282716) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519691862294538) (lf 1008911876090396736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177961) (lf 7748461248061741924360) (lf 16175177961) (lf 16175177961))) (node (node (lf 95118293049483) (lf 11543273516) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174817455) (lf 1116998268757737512) (lf 16174817455) (lf 16174817455)) (node (lf 14430134423) (lf 8855446081551400173658) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 1044950571666784268) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182836931262867980292) (lf 7379400270195359711248) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 113261241024556) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 860285396503117862) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 1044932981225308198) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663781805736280084) (lf 810733698323644444) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 70922862567481) (lf 131953475846196) (lf 70922862567481) (lf 70922862567481)) (node (lf 1117024664621449416) (lf 127556906377290) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440955) (lf 1062950674377441336) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617319431) (lf 3375481) (lf 2617319431) (lf 2617319431)) (node (lf 162731479343112) (lf 8265123215508996046876) (lf 162731479343112) (lf 162731479343112)) (node (lf 16040714439) (lf 1008916274136907848) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 882780301540491272) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 878304194132918326) (lf 11745239183) (lf 11745239183)) (node (lf 92487031319406406334308386) (lf 16912449576) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133398278219) (lf 1004423672310235144) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 8117333085738890510356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 1008885487810969616) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 9298276000423524368428) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 93466273767466) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 1062940779310055462) (lf 3178765) (lf 3178765))) (node (node (lf 270363) (lf 7379472334386467536924) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 129757942898796) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227973) (lf 1062950674914705464) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944578930204810) (lf 1008900880973791272) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 131955221397648) (lf 16107044948) (lf 131955221397648) (lf 131955221397648)) (node (lf 7986798647) (lf 7231790286609372577804) (lf 7986798647) (lf 7986798647))) (node (node (lf 79724190736521) (lf 13087801408) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 7084360466799689891884) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675162) (lf 105012756185100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 7748461254658811691028) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1515669) (lf 98965710602256) (lf 1515669) (lf 1515669)) (node (lf 35738222026797) (lf 117659421818926) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 120952655151164) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 1044943976610185258) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 810733700471226396) (lf 1237135) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 105565599039546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9298240007368016167084) (lf 8707493781512778776584) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440975) (lf 127558113525820) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 945864781184254022) (lf 1138821)) (node (lf 319523) (lf 9297996768450533867548) (lf 319523) (lf 319523)) (node (lf 1646789) (lf 109964048269376) (lf 1646789) (lf 1646789)) (node (lf 1974385) (lf 6789203534629336137736) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 107214463729704) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 1116992771199516712) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 8265105228598277226574) (lf 64327672045637) (lf 64327672045637)) (node (lf 17249018089) (lf 882782497342455820) (lf 17249018089) (lf 17249018089))) (node (node (lf 10403094675) (lf 981902379597906006) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 9297996777246626889772) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890977949) (lf 882786897200971796) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 891794097865015316) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 138548129792016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899516968988) (lf 8043645206227906461748) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16577781927) (lf 945864778902454335) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 909824989048946738) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 123155772080156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 8855446067257749012544) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974505) (lf 828737106011947016) (lf 1974505) (lf 1974505))) (node (node (lf 6346382602072256233604) (lf 837765192699297838) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174653585) (lf 963880277192015912) (lf 16174653585) (lf 16174653585)) (node (lf 9076798001593970114710) (lf 9150666047623862812768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 990868891620835340) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371454885892) (lf 8043483056850111528976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35737953542185) (lf 131952938975276) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 882796792805621798) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 891803990382575654) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 900805692213231644) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601568) (lf 1008905279020630068) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 990907373118521426) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 1044942878038065208) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 58827026571307) (lf 9150593952646429409308) (lf 58827026571307) (lf 58827026571307)) (node (lf 15101190345) (lf 9150593976835685220424) (lf 15101190345) (lf 15101190345)) (node (lf 66528306045013) (lf 909801899304763400) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222791) (lf 981891933365026870) (lf 11745222791) (lf 11745222791)) (node (lf 100617462112403) (lf 1008923970718318632) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733439179) (lf 1062924286098661384) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606910172) (lf 6789203541226405904404) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1761431) (lf 7379472327789397770256) (lf 1761431) (lf 1761431)) (node (lf 94905178124558541550665754) (lf 6863008546213539004462) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 127556168073266) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 801734199945347114) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 8264916049926136627228) (lf 221199) (lf 221199)) (node (lf 11953940565910847266882) (lf 123157516910646) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13429734148749317144620) (lf 15570206815) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162439) (lf 990899676335603772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9731907717) (lf 878287698908119056) (lf 9731907717) (lf 9731907717)) (node (lf 59927477723179) (lf 837765192095219752) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 123159664394326) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 8707529812508821061644) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520417976457) (lf 1135017070347386952) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412501) (lf 810742496564248620) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555817045) (lf 891789698409218060) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 828743703081713684) (lf 2105567) (lf 2105567))) (node (node (lf 1515657) (lf 7084387473004291375120) (lf 1515657) (lf 1515657)) (node (lf 68723570860085) (lf 138550143057966) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241477) (lf 7785406524) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 1062977066817650730) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 9297969746852769595420) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 9298023806540972556346) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399366828) (lf 666607515668217864) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3227987) (lf 129750157590588) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 127556637327430) (lf 1204359)) (node (lf 15369412781) (lf 8265006121918684200988) (lf 15369412781) (lf 15369412781)) (node (lf 1908937) (lf 113262583201856) (lf 1908937) (lf 1908937)) (node (lf 202318730371182) (lf 8117369107938839773192) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 15944059559941) (lf 1597480) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040452267) (lf 12482723880) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509879316) (lf 1008926169741606996) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315186360) (lf 76973599064076) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161207443) (lf 1135026965952036954) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160135155868) (lf 990873288258060308) (lf 123160135155868) (lf 123160135155868)) (node (lf 8657969217) (lf 945837293393559572) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143888187405) (lf 8855446040869469945872) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 900818887158333492) (lf 516151) (lf 516151)) (node (lf 136904835915977) (lf 127556637941830) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326259) (lf 127555295150130) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (node (lf 126456052433063) (lf 963856087936303132) (lf 126456052433063) (lf 126456052433063)) (node (lf 8634058124478159274122) (lf 113263120072776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 127552476119048) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907278172292) (lf 1080971124630487086) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131953073684624) (lf 1135017065582231592) (lf 131953073684624) (lf 131953073684624)) (node (lf 1761481) (lf 107764958093380) (lf 1761481) (lf 1761481)) (node (lf 68727732084845) (lf 747678906030800916) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 99516339626131) (lf 774698303698042896) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 8265069181109560524844) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450695200) (lf 1062954526560845862) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 8117450189224807006246) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 1008892084880736284) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559265) (lf 9150422830154240180278) (lf 17248559265) (lf 17248559265)) (node (lf 15906726059) (lf 1062964968028889170) (lf 15906726059) (lf 15906726059)) (node (lf 3408193) (lf 8117513249515194957880) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 9298275991627431346204) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101190289) (lf 117661569302606) (lf 15101190289) (lf 15101190289)) (node (lf 112434676557187077582389300) (lf 990866692597579784) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 900827140340645946) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 1135030259721961512) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733373595) (lf 666609717040283660) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105000063196) (lf 7453286327881157722132) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14429905047) (lf 8264916043329066860560) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109979) (lf 9297996778346138517550) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 882810542673657912) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 828755797709619242) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 6862972507520915324956) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 1080963973643927606) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 6272523563778688778248) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342663) (lf 127556636950588) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2885787659) (lf 878296495806578716) (lf 2885787659) (lf 2885787659)) (node (lf 1417387) (lf 864790088797028392) (lf 1417387) (lf 1417387)) (node (lf 102158438020455122562727954) (lf 123159932829786) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 6789167508031340363788) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 14631329882) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299797) (lf 7084369473998944649260) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398294557) (lf 990868890211549196) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 945837291111677972) (lf 2056415) (lf 2056415))) (node (node (lf 6107144219) (lf 8265006115321614434320) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977645) (lf 819754093865517108) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876165) (lf 945863686705791044) (lf 1876165) (lf 1876165)) (node (lf 3506473) (lf 1044936280565547058) (lf 3506473) (lf 3506473))) (node (node (lf 4362346513) (lf 100066027552796) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 9298059835337991585850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 8117233999950018412552) (lf 7584211023) (lf 7584211023)) (node (lf 3408215) (lf 1044946177378304068) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1044956073922625618) (lf 1597587)) (node (lf 15302230148) (lf 900805693018800156) (lf 15302230148) (lf 15302230148)) (node (lf 1663051) (lf 123158187999296) (lf 1663051) (lf 1663051)) (node (lf 16175194345) (lf 828737102253850632) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887652997286160605194) (lf 123158389325864) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12953444525) (lf 900825483422728232) (lf 12953444525) (lf 12953444525)) (node (lf 12618104422856248672278) (lf 1135039055815114836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 1044943974596919308) (lf 8255135803) (lf 8255135803))) (node (node (lf 1220629) (lf 702640709391581200) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 900814489111822380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553499295900) (lf 127558315311124) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249050849) (lf 127553281884180) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569877) (lf 9298239956233342550032) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 12080283700) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 108859436556358) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 909828284765143096) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 1116978477548601372) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339913230) (lf 123158724870216) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 7748515291257270468616) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 13087703092) (lf 5301739535) (lf 5301739535)) (node (lf 32439284441139) (lf 14630469672) (lf 32439284441139) (lf 32439284441139)) (node (lf 2040033) (lf 882780300131205128) (lf 2040033) (lf 2040033)) (node (lf 68727329235005) (lf 747678909788897300) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 810733704834072708) (lf 900799095143464976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622839) (lf 8265123224305089069100) (lf 16711622839) (lf 16711622839)) (node (lf 17248821469) (lf 882798991828877354) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 945847188998209574) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489084564) (lf 6641602571436743295004) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 864791189650931766) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 1062970465587028060) (lf 16846250155) (lf 16846250155)) (node (lf 3522881) (lf 8707854095871248138296) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 864785690750451752) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174882961) (lf 138552290541646) (lf 16174882961) (lf 16174882961)) (node (lf 8121147507) (lf 6272559594774731063308) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224988445433233416) (lf 1008913531397734458) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1089973376486105234) (lf 783720898799976492) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 138003407855771) (lf 765688908842614796) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 801722105317441556) (lf 1056879) (lf 1056879))) (node (node (lf 1515671) (lf 95667175669776) (lf 1515671) (lf 1515671)) (node (lf 1126004372998078618) (lf 900815588623450158) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 107764957872188) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 7453367404769078444074) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 7084360458003596869660) (lf 1269911) (lf 1269911)) (node (lf 125357547602052) (lf 9298167919530025418806) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507057823917) (lf 7453115184498247565320) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195211) (lf 111058459639868) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597722763) (lf 900827138327379996) (lf 9597722763) (lf 9597722763)) (node (lf 1417357) (lf 1008905279020367912) (lf 1417357) (lf 1417357)) (node (lf 1089990970752647314) (lf 136354475212896) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515448) (lf 7231925394598193938444) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (node (lf 12416622741) (lf 9150404810258172526636) (lf 12416622741) (lf 12416622741)) (node (lf 68725987057693) (lf 127558315245580) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 81371645575188) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 7896107262643771342864) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 102266661453876) (lf 68723839311917) (lf 68723839311917)) (node (lf 6912794663) (lf 127556503724100) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 127555294691378) (lf 3244331) (lf 3244331))) (node (node (lf 10805813393) (lf 9297978754052024352796) (lf 10805813393) (lf 10805813393)) (node (lf 180324806475784) (lf 136351925076026) (lf 180324806475784) (lf 180324806475784)) (node (lf 16175194347) (lf 747672308961034248) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 1044956072983101508) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155659) (lf 3277149) (lf 1062957271984472132) (lf 155659)) (node (lf 1843361) (lf 8264979100320919928860) (lf 1843361) (lf 1843361)) (node (lf 15638012103) (lf 9298167921729048674362) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 1044928581165465608) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 94560953106467) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 12214255656) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 981897974504915022) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130793) (lf 8117396131735627300876) (lf 16712130793) (lf 16712130793))) (node (node (lf 3422773267) (lf 1080977173353726030) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 837764094328520748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861148) (lf 860278798225293332) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067569) (lf 882786898610257940) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 119856431841296) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 105565196386356) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 107764958265412) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 882803391284674610) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 1062970466124005468) (lf 4630585349)) (node (lf 56628540203047) (lf 10469670940) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 1080969471202066496) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952557) (lf 8117396129536604045320) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720901) (lf 13087637548) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174669969) (lf 1135012667535654952) (lf 16174669969) (lf 16174669969)) (node (lf 16577650887) (lf 9150593986731289870426) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 945832895347048460) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046450943836164) (lf 85771570872336) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558569) (lf 11543412780) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 860288695038050342) (lf 1843423) (lf 1843423)) (node (lf 17248952513) (lf 801732000922091558) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280076) (lf 819740897712603164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 136351522422836) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 127558315753546) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 101162854875192) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 9150566931048665137180) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 1117002666804412488) (lf 13893165199) (lf 13893165199)) (node (lf 66528306159701) (lf 8117477194329896861704) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892722831) (lf 900827140072210486) (lf 13892722831) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 123151745450024) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626206978123) (lf 127556167729160) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 1044928581970771988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237139) (lf 1134986279256391696) (lf 1237139) (lf 1237139)) (node (lf 1116998273120780468) (lf 7379508373079091216430) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942183) (lf 882810542271004722) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 801734196187250730) (lf 3244301) (lf 3244301))) (node (node (lf 270359) (lf 94568469331996) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 9150485880549023481910) (lf 1663171) (lf 1663171)) (node (lf 68727060930661) (lf 129757942218847) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260741) (lf 891820483057057852) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053944579064422538) (lf 1116987273641295912) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131956429406352) (lf 16643981396) (lf 131956429406352) (lf 131956429406352)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956877) (lf 13423370312) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864371) (lf 7379508371979579588652) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029609626) (lf 76972189777932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 8117396136133673811988) (lf 2105595) (lf 2105595))) (node (node (lf 12416458889) (lf 810727103401459728) (lf 12416458889) (lf 12416458889)) (node (lf 35738222026781) (lf 123156980039726) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 15569772604) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 8707755008982864412714) (lf 3522845) (lf 3522845))) (node (node (lf 1564823) (lf 7896017197248293535772) (lf 1564823) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 864793388674187322) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080994218402152620) (lf 630578722407284744) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3457359) (lf 120954064437308) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1044956073117319238) (lf 1204357)) (node (lf 352291) (lf 7379562406379015110684) (lf 352291) (lf 352291)) (node (lf 13490495625) (lf 900825484228100160) (lf 13490495625) (lf 13490495625)) (node (lf 1657395039200723052) (lf 801715504489578504) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7453250302387237781643) (lf 107214597963816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 1135007169977434152) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 9298167932724164952142) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185273) (lf 891789696731414540) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 1008923977362178134) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 7379562415175108132908) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 891794096455729172) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 1044946174157078548) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 9298086833846011674640) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 945864779774967878) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 945853786067976242) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 131951865233436) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 9150593972437638709312) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105585) (lf 882780298319200264) (lf 2105585) (lf 2105585))) (node (node (lf 702640716170477700) (lf 13087653934) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174817425) (lf 1008916274136809512) (lf 16174817425) (lf 16174817425)) (node (lf 15101255881) (lf 9298240000213807661152) (lf 15101255881) (lf 15101255881)) (node (lf 16846119099) (lf 1062977064804384780) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981059645553156100) (lf 8264843985735028801552) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 66524816023605) (lf 136350985551916) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 990883183862710310) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 127554489384998) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 10469310492) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 1135006070466052148) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 1004423677276291154) (lf 16040960235) (lf 16040960235)) (node (lf 3326269) (lf 882806689819557944) (lf 3326269) (lf 3326269)))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 58827831894059) (lf 9298167905236374257692) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174932169) (lf 9298167929425630068808) (lf 16174932169) (lf 16174932169)) (node (lf 66528305913909) (lf 8117513223126915891208) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706439) (lf 1008913531129298998) (lf 13892706439) (lf 13892706439)) (node (lf 133602945179827) (lf 1135024762163740712) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139091) (lf 105012488208392) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754468946156) (lf 801722101559345172) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 12282159251) (lf 94567664025616) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 9297978763947629002798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 127558315556914) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 828755793951522858) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 9150359765465805717532) (lf 188431) (lf 188431)) (node (lf 11953868501719538221060) (lf 136351656640566) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429788193594314407980) (lf 15571083380) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3211591) (lf 127556502716476) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13490069641) (lf 107212047712272) (lf 13490069641) (lf 13490069641)) (node (lf 59926403964941) (lf 11677319208) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 131955757547606) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 666609718449569804) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 13826023502) (lf 9731940489) (lf 9731940489)) (node (lf 33538930286613) (lf 7896017206044386557996) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057755) (lf 909804096918732812) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 882786895388966932) (lf 2105535) (lf 2105535))) (node (node (lf 828750302433935496) (lf 102264245534736) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064438813) (lf 7084369478396991160372) (lf 33539064438813) (lf 33539064438813)) (node (lf 1908965) (lf 891820484734795844) (lf 1908965) (lf 1908965)) (node (lf 3211559) (lf 127554758279210) (lf 3211559) (lf 3211559))) (node (node (lf 2214830097) (lf 6863008536317934354460) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 109963645616186) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 7453376426261984362564) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1062958371496099910) (lf 1597575)) (node (lf 15369412741) (lf 9150449837458353291292) (lf 15369412741) (lf 15369412741)) (node (lf 1646729) (lf 12885590080) (lf 1646729) (lf 1646729)) (node (lf 202318730371180) (lf 1044932979212042248) (lf 202318730371180) (lf 202318730371180))) (node (node (lf 24740957921293) (lf 113262784528424) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745419407) (lf 1008908577555300392) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 1135026961187029076) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 7748515293456293724172) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 1080987068958376032) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 9150449846254446313516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 1004423673115541524) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 1044956069761875988) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537319477261) (lf 9150593946049359642640) (lf 33537319477261) (lf 33537319477261)) (node (lf 516143) (lf 8265042163909842763828) (lf 516143) (lf 516143)) (node (lf 136905372803301) (lf 127556637155398) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 1062947376379822130) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155205) (lf 3539313) (lf 1155205) (lf 1155205)) (node (lf 126455515504774) (lf 981870486714220572) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695823) (lf 13422461000) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 1062924286098374664) (lf 7986896947) (lf 7986896947))) (node (node (lf 774704907479523460) (lf 878301994975412276) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131954281660560) (lf 13825065000) (lf 131954281660560) (lf 131954281660560)) (node (lf 2040023) (lf 630578720997998600) (lf 2040023) (lf 2040023)) (node (lf 70926889558125) (lf 7231871355800711905300) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312389) (lf 819734300642836496) (lf 10537312389) (lf 10537312389)) (node (lf 12416639157) (lf 1008900880974118956) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450695200) (lf 1062940778773078054) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 1044942876830105638) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 1116978477548240924) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231119008) (lf 9297996782744185028662) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 127558114336860) (lf 16040943819) (lf 16040943819)) (node (lf 3440961) (lf 1044950574619574328) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 810742494416699432) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174932113) (lf 119860592590926) (lf 16174932113) (lf 16174932113)) (node (lf 112434528969722038816768052) (lf 1062977064535949320) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9346855575561) (lf 13087752250) (lf 9346855575561) (lf 9346855575561)) (node (lf 837769598330101906) (lf 1117024657037197352) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 138003542139035) (lf 860278797688422412) (lf 138003542139035) (lf 138003542139035)) (node (lf 140754468831452) (lf 7748434233061047418900) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 1237141) (lf 9150359758868735950864) (lf 1237141) (lf 1237141)) (node (lf 138001260044443) (lf 105564793733166) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 945860937456959544) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 882798990016872490) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 95667980976156) (lf 1319055) (lf 1319055)) (node (lf 125357748953282) (lf 1116992771199762486) (lf 125357748953282) (lf 125357748953282)) (node (lf 132507057873069) (lf 6789032397843495747592) (lf 132507057873069) (lf 132507057873069)) (node (lf 3424585) (lf 1062958370958917692) (lf 3424585) (lf 3424585)))) (node (node (node (lf 5033271307) (lf 878297595318222876) (lf 5033271307) (lf 5033271307)) (node (lf 11611234445) (lf 900818886352863272) (lf 11611234445) (lf 11611234445)) (node (lf 1089990970954113218) (lf 136354072559706) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 1044928581433901068) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187981) (lf 15033983072) (lf 1187981) (lf 1187981)) (node (lf 11363716799950966136852) (lf 100067101294636) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 68725718605853) (lf 1004423672578670604) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 990873288056471572) (lf 2056383) (lf 2056383))) (node (node (lf 3959644179) (lf 9298023783451228373008) (lf 3959644179) (lf 3959644179)) (node (lf 35738221977629) (lf 9297978767246163886132) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (node (lf 3522857) (lf 828760195756130354) (lf 3522857) (lf 3522857))) (node (node (lf 6509830161) (lf 819740899725983772) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 12482936890) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 1044916486537379848) (lf 7584210991) (lf 7584210991)) (node (lf 3424599) (lf 8117513256112264724548) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 873778601320824964) (lf 3342691) (lf 990907374527807570) (lf 873778601320824964)) (node (lf 15302295684) (lf 8265042150715703230492) (lf 15302295684) (lf 15302295684)) (node (lf 12175328519692063694914) (lf 131954281152576) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194345) (lf 7231952413996934955016) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887652997285959254020) (lf 131954482479144) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745468561) (lf 12885426216) (lf 11745468561) (lf 11745468561)) (node (lf 12618104422856248573974) (lf 1135043453861691476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 891789699818504204) (lf 16980599027) (lf 16980599027))) (node (node (lf 29139004465171) (lf 6641530507245635469328) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 8265042159511796252716) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1062930883168428052) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 1062930883705405460) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569869) (lf 9298275985030361579536) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 117659824472116) (lf 1564847) (lf 1564847)) (node (lf 1080992019110461640) (lf 945866978798223434) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424567) (lf 945857082320977976) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1613957) (lf 3309941) (lf 1613957) (lf 1613957)) (node (lf 1333096278779019272) (lf 1134992876326518812) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13893198023) (lf 131954818023496) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 8117450172732132589576) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 963877534721294388) (lf 5301985295) (lf 5301985295)) (node (lf 63225610002451) (lf 15033172008) (lf 63225610002451) (lf 63225610002451)) (node (lf 2040009) (lf 909801897895477256) (lf 2040009) (lf 2040009)) (node (lf 68726792364093) (lf 6789167512429386874900) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237015) (lf 9664004112) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 9298140892434703007788) (lf 12953526453) (lf 12953526453)) (node (lf 2105569) (lf 1004423674591936554) (lf 2105569) (lf 2105569)) (node (lf 3211529) (lf 1044956070969835558) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084556) (lf 6715389547731715719196) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 614467) (lf 8265006136212335362102) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 1062972122370768988) (lf 15772246187) (lf 15772246187)) (node (lf 3547567) (lf 990893080876646456) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (node (lf 837765199746654346) (lf 900814488306286632) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16175079569) (lf 14362001492) (lf 16175079569) (lf 16175079569)) (node (lf 8121147495) (lf 6567707499954620760076) (lf 8121147495) (lf 8121147495))) (node (node (lf 1224996691971784716) (lf 1135014320964337722) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1089973376620322962) (lf 8264925065921484406828) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407790235) (lf 860285394758287372) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 828743699323617300) (lf 1007735) (lf 1007735))) (node (node (lf 1319061) (lf 9297942718657935556624) (lf 1319061) (lf 1319061)) (node (lf 1126004372998013082) (lf 9150485876150976970798) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990851) (lf 107758515421244) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 8117450191423830261802) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 7379508363183486566428) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 9298239977124063477814) (lf 1630279) (lf 1630279)) (node (lf 139104396091565) (lf 7748263089678137262088) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244363) (lf 990907372917112892) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10403029131) (lf 13087506460) (lf 10403029131) (lf 10403029131)) (node (lf 1941677) (lf 1135006070465789992) (lf 1941677) (lf 1941677)) (node (lf 8929206034056095482002) (lf 138553498501216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 1044932979480477708) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1543675923) (lf 113262784577614) (lf 1543675923) (lf 1543675923)) (node (lf 101167217918100) (lf 9297978762848117375020) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725718556701) (lf 1062954524816015372) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958079) (lf 7453367392674450538516) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 8265042144118633463824) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 837768492375031860) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 127556502937668) (lf 16040927463) (lf 16040927463)) (node (lf 3260715) (lf 1062947375842558002) (lf 3260715) (lf 3260715))) (node (node (lf 12953329821) (lf 7084387479601361141788) (lf 12953329821) (lf 12953329821)) (node (lf 13490512069) (lf 138550948364346) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 1044926382142177288) (lf 16175194343) (lf 16175194343)) (node (lf 3440987) (lf 8707854102468317904964) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p28994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x138a273c52909cd40de1e39036a2db0f148b65167867a459a89ac573226944a61e49128a0fb0e7483e50cd8b1e43328c1c02d07a5460609690fb07a51dc642587708ff3205c3fc479f90961e7a8bfc25706b145f60bf81b8a2f708cc11a9179801645de2a6821ea2eb1f2441f4f39820244f275bceb71e7145ce0428262a2e31d6c41f458d8b1a161434a516f8baa176c2b0516d80b6163c1fb40cd819a032400f43d387760f4a8b5c0110aa608728b4c559002e08da8b3c39d0cde052c18c4f338a3e1c5c29a4eb986ce458a23dc3c908f53ade75b8eb909263cca75bc48b090e3ada8b2c37b22c713ec8aa5161801608e28afc173034945762458ff6a2b7124c2458ff8a2b3062406081eca2af1c3c291915308de1fec3fe886510b620343fa8535038e12723b3c70f09f645140f98819034a1efc3b3515583f244da8a9c1790d3a11bc265515180de453e101816ea29b1a941ad45398a3e14e21edc03307b5452e2c285a08bfb17fc2fe8560a2930e740a58314a28f2044424c84b1091451628f81f309f614d26f0ce351bc606646fb4dd99bb237840ce819f1ba537866fa81991bc1450e2c2859c9bb337b46ec819b1c6545062b9827f043944fe14c861f056543e62ba90f8a0033c648008489203d44f61dd802d025643ec1e9447b8c8a11ea585cb0b142e282c1b289cea27705f405281b89e7b1c6c2ef86ce9e733af479e84891e7144e677e8fe309123f4a23dc11b08f544de28f87170a6a42cc1d65121878e16fc2b04b0ba2422c5c1b38b0aa26b00dc141821c86bb0e6c1ae513383a607740b7513183b607a40b743dd807e0f72897d123225b07ec0ee81bca257044423e51298a5214ac23b51278b1a1624380512584ae0d6a163c211058d448e0fd816ea2430dbc1bd8beaa23f0f24088847aa23b1a941ae4bfd984228c41b38bfca1431c6c85043b78e3e0eda88dc3c908f544660a5831aa22f161411a5061873208141db4785a0c21e1288ac0bb051d0d7e1cd835ea2270e6c352835ea22305fc0df510f8b7e0234132510d8a2211aa128c20f00ea0942303c6070c0a15821e7c3bb079d442e107807504a944264bc8a1b012e2c6a3bcc26f0ef1441e0159102a20b083c03d8254a207159c1ea47798ace16ac1dd820f00ea00ac12a877907a91f2640587c8a20315d401f821e8eb7202c3ad50ff806e086287ec3bb033641dc42a90fb8f961d763d8875ca1f300fc10e50f79c9e39542438e3ea1eb15542ab86b0a1e7153c2a886b09783163c5e050f182460692877c3990e52082c1db50ed8e3e1b4a875c71321d317dc873c81321cb20cc4188614a1c717dc2e48612a1c31c2c1d550df8a3e1c4c29b50dd8aca1aec2e850db8f1a1d5a86cc3c50a5a14ac1fb46898d121a3c380478d90a61e3286bcb2b0b9231fa86ac2fd21a700ec10f50d1823611fa183c395060d1f0e01383d100ca1cfe39f87c2a1530e4485450cf804e0f42866c05b053208da865c56f219309ec85650c7810610ba862c18102fa10ba861c7b3218321943c241a38a3e14dc0d1880f217f216c3af50a78cc6429a3f1c7130a3e17d421e861520c21f8a05bc6a10d3e1582059c0b3001a02da85ec083086142ee1cc83b6a17317dc30a50b78bee089414750b5810610ca859c7bb102b205c40a50b18ade42be13e90ad806e0872855c395064e42a60fc83aea14f0e5411285f7051e073c18450a58d3a05e41a650a387361ab4850c5fd0e01427e294839b0d5e1c020e1c64502360b6a0e0c1c103a6070a846c54b211a174242ac2ed09260404096473f90aa1cfa84ec0f1083201c21c4c34907420e2284dc04700d1426607b80b0a12f1a94380509588b22afa849c71b0d99424635c85d0a11f1cbc3e0508d9042214c40d508b8d72124432c50898b521732842c02f2109421e2d5826f0b99421607880b0a1070f442e890818f8a208e4218822a0ff183415a50798d7619623bcd0790ef11cde39b883d0cb141f633a8155063141ee07c80708fb71f6c83cc8530f8141de2b4802d09260f5283ac55f0aa20f72839c6430d5e0b72838c48b020604b23acc82b0eb141be0cd80a0a0db15bc10d506b810202b2833c4150b36174e343868d0e01173e1e390668a8b174c2a285cea0d316a42e850678b7e0234218410b821a042c0f646d78a5a182422543d987860f6236ac6d50dce1b5a3e7c5850f9d41960a5833702dd41268248778a0c71b9430a886320c3219441647cd90a61f6a397c72f0f99416e1e1905aa0bf214c3bc505d8ae20f7282dc40d07b141660a681ec9ebb16ac2d48f5c8fdf1cdc3f747cf882a167a3c8c7370f211cc639887cea0af0bf410c50558ade0872829c3c307b54146201859ea09f0f0c1ee504d8ba2412e3ed904990a62082823c7070c291dee316859e8edf1dbc42a877aa08b1c3433f5043878610041ed476d90a61db23c7c78f0efb210c3be5041822204f23a8c8130bdb20cc3a845e98bda153c2f4414f82a2053c00f503f8292051c00f503d8d460604272503b817603825e0c05b04712a963d1886510ad0eb61c883ac81b7025c06d4a8d954a0cbc190832d15192a9681c8bc106462a9281cc32506622a0a81bc17d030210ca81ac1d703be06fa819c48d09023ee2818c46f11e540be37786e702fe0d72816c3c9078e3f747f18fe7098a23d2815c1f90755) (ReplayFast.packedGroup 6 0x48ae0bf911c8b4b05d427a90f08b47168c2a685a4a39f1c1c27c91e28ec7473c3b152298e2613ec8f15227a19e48963a880dea44707cc86747a78f4e0692839c6f120e60c623f3c7e71025488615e90a4a43f043c16b521da316446688c86c4a4370f241e384e2a43305fc0de52178cce0c1a90ac65102463c628e2d1c50fc91e9e3b287a6a42700d4056453789fa14da908c1750995483e04d920d8e9a1f2a01cc03920b9477e05f824723bd00ce01983d8a417162c1fa5209830214340df52078432086c00692058a9e098a901c7f7102148063fe880ea3ff0cec87751fd875a069c8fdc7650f7547e60a684aca3ef15bc2d051f584ae444a8e5c173239547ce0bd817d003d472e1b991caa3e312ec232475580c618443aa80e2a3df07b4189829aa3db018c8ab51eb82fe444a8f4c6e90de21b4a8f3c5d123cb1d3441451e3a1d2461a8f0c71d0d4a1b4a31fc63f0e01477e2fd828ca22307fc88851dd807608828edd03708954766015809ea3af1a8c28586d2a3530dfc8d447d78fae0ff28eac1ef219e17e61b985f8a3a702ec06f51d18df20a6a8e7c82b21711b1e1bf86c6a39b05cc8e5c69b069d47262da8260a0b314ac82c47d98fb2204a8e3c1370262007a8e2c7f7093d464e8c98612a38700e41ec51c18ea214e28dfd0c10e9d46f60f2816ea377053c18d51b9863e05ba8dbc0bf087942863aa80de8d8f07c427e91368ccb1abc27445f98d3605cc1c984fd0e1207cc28f880d101e1e8c85f881f069e0d340d281a70d8e1b1485080750b5618d408085cd1042417c3c6854b04a60b1c33285f90ed546d60a58318a367154416d51b1875a468406f51af8b0a08da8d6c57107ad46ae8d083aca3531c2c1d651a78ae6086a8d2c18109cd468e03180e0a323163c1fa506f8d3641bc2fb8249105a43043d191910519185e0c586af09cd184630b86dd0c2146863a987baa33f07e48cec717075a466e3dd88150a714666018821e8f1320543c4519782960d1a41bc7bd106d465601890fca32745fc29c5191839a0d3a026c04d00e1463e0ba869908de132a8bfc815106945662fd828ea2af03843aa8614a2a71fbc3e351258d32132a88cc81f101d44568c3875101c1440e01d90fd8ade087a026c04b009a07b23afc7390ebd438e0e8881a8eab1d5441b50e180620862867c70909fa462a3d4c7a9103142ae08d864505b9429e00580150279428636285650d8d420e1dd9082a13b19848ab5091873a44620d1c1f303451f0e1dd87c2a1170cac85345358e1e14d2837c70721c540ae014906e90d3159484548678aca424206dc1ef01b521961cd917e90c714a48ac485b8a42454a42cc6a1214121561cb911490a70e7c892484b87224382421c3bb220520f61dd90ce906700b487e48318e2e42aa40bc02d10a9202e017909c8587084416143af87220eba146c39705190956107825484a7083c1294427877e109a400c1f520750fa61de83e886130e54184422d841a08b2115c20d04550a3e1cb828e88470efc211428b872e0a2a164c21105910b1610882c48f7f0e4481543ab87220eaa1d4c39107510e9e1c883a687a30eec1e843cd87760f321eac3bb07a911ce1e0847287cb0ef41f243e7877a0f9a1f5c3bd07d511c61e084708877149421d44c98a4213223dec7bf0f791ea63df87a88f171efc3c547778f7e1dda3aac7bf0ea9074640b81d08ecb205c3b247e9902e1fa23d8c81710011d4e40b875280131ec400447af8f621eba3a6c7b10e991d0e3d887428f2b1ec43ca473990161ce2404c80b10111d2e405874a905720cc41847e790661f9a3ecc8330fb11e0e41987828ee720cc3b947f190961fc23cbc84b0f2d1fde42587f68faf212c3eb481f90b621623fec85b0ff91dae432876a8e77219439d47fb90ca1fea3f9c8650fe51e8e43287a28f3b21943ce481d905620f2403c82b100d1eb641587ac900b210c40247df90861f7a3a3c8430e8d152e429854a8e5b214c39647eb90a61faa372c8690dc9206e43386e48ed7218c372454b9036152a3b4c81f0a951d7e40e854a83a31dac0e8473b8ed20742004c73b00111ce639c80088e6b1cd400447338e660022396c72d001114de0f9851f0a6e203c42d875f02e6069442c869b0d8a203443287a305da0d328c6c43f08690d361c9834c869f0e4c1a744cb8a42132a24cc52309311276291849c8937148c24d449f8a46127a21ec525087910861df8420884b0efc212441f877e107a23ac3c108e9462e28f85348a63147c29845338a3e14ca82ec3c320b93cce0fc8f32a29b0e6c8a643db87860f6a1dbc399076d0f761e183dca23b0e6c88e512b879244aa8c4c33f20c1461e0fb90dea30b1c5c85451058b5a4412862c3c72189431e1e390c6a1a3191486850b5878e42d283bc3bb20ed42961c990a4a17b0f1c85e503d8a1e40f282bc03b20ad416e01e905a85370e7c14d444b8a5a112a270c52909c10f5e1e183d6886b0f1c21a442f878e10ba216c3c708590c5e1ce831686370e7418d431d873a0c7223bc3c908ed0d861cd836086b70e6c1ad435987360d6223fc3c908fd11e61e4847887eb0f141fa44ad8a5612b218ac39d06290c661ce831887ef0f141fb43f3878a0fca1f7c3c507dd0fc61e283f088630f1c2184433878e10ca23ec3c908f913a629484e889cb14a427244e38a52)) (q (ReplayFast.packedGroup 6 0x1402211c0770b52108a838c2f5049e066441f875b20e14b0e2d5826f22154b061858238a57f1a9436752bd86160b6a95dc6f10dd21b3a91dc67524754ae62a7854d087e0fcc95bc0130861413603b85a9209a108a12dc25b030e0d6295ac4cd22554ace164881706e61962958c71107564ab66ab867ea3fb07c48fe52ab81ee02ca3b0c8490ec14aa6084863b08e949f60808124a4e7001c164525f882a16826d8c5ab0ba1355e3de88509aa70b243ca87688f571e343d54d3993de08944d44d258e220eba684c37f161933e61cd839d07322ece4fa8bbb06ce2eca678c37317cd334e5ac802d0eb204aa5acc7c720ed089e92f8cf91a664ab469c82e105f24aa41138d551a12355c6a992b1049d089e95482f919f234cc9568d392556089c66990b11a31089e1dd86ef0b861bdc36782e1073a1bec016849319e218cc0818db11a4a42c434a8d411ad209b435d824f04fa2d6441c8b45044e0ca457f4db18206124c0168ce5049e49cc41f4b59873a0e7c1cc8b5924fa2d3a678cdb1216233c2958c83f0f9241da67cccf919fe42c46e24d2584f6349267cd13519f14abe17c925e9a670e6c1ce82fb243d33e613f8cf9073e0e6469952ada55215a4955cd7d216233a2954cd032162372a953c5ab0b994a9600980b0a547003c00c80aea5430f5484085cca0f316ac2e883732209093e245863320f1089e11d820d07360e741cc8af51602089c127854aa53718b42355295890e195a949c0f10a76105c235529181e201c2946c0f7015d4a2e2d588669b4b16ac2d48d41252a3692695c34b1a554a262ba90aea4bb49dc6cac7810e9649e266bc34b1a7508ee66b928b047535c639f83d2998f01d403b8d3b252a35c211dd28d0476335a160c027252508ee1ce839f04764a441ce839f04660afe005821c847708ec13f8dc484774a846be92891a8208ec6ca925d198e0fec0238027073a0e7c11982352536004c2aa85771a9a0afc6d28431086e0f9c39782c0a51309d41cd839d073e0984944825ea54335f42b48dcaa53f04243964bd7864e2f5a94ec4cd08ed3ce62498f3888270e741cc8412a5370e6c1ce839f0466005416f855704694a6603a809aa52f14ec23542c18f820f4215fc5ab077608441cd839d00f60f443e0854b0e5a0b0415f8bb2a5274a4c1e8529587360e7c2df808d04cd4a4e3e5874300d14a3666b839d073e4a34948c54d04694a3e2aa8430a51b335c1ce839f209e002c119423b873a0e7c2c7805b04754a2e1ce839f222d4a262aa801304754a1e00980aea3f747ec0d2528582721452941c43f0b9d4a0626690b4a4f71284938c05107e9498603b809ea3930d9c1bf8c008adb14ec28e4411882215b41eb4d3987360e7469ac11b0c8a0b7a699c625056534ae000800304aa1e3c1644d2984f24722693c82d0c291b963c586e499af4a0466b4d2587360e7c9384d2384c2097c683c54f001a087266bd27b19ae34a46918d251a4e07640f0839d073234ac68381b9033226fc4e18327134134ae01d8d3324f64152691c27104d6348a692d27b24c20be417e8d291a723494683928119ae34d487c8d2a9a6b066431a810124c20b841dd8493102e1d5c3ac878d0f8e0b24883834b1a4734d48e48d22a50349ec1cf839924ff03dc15851c987360e7c8e4527ba4c20854857927aa4fb0ca409591710cad49ee93d8d0719ae498410986f707361bbc0ec81e1228209d469a8d290372348c0cc927f24fa349c17c8d390d9e349435d834b141949fe6948d350dee1bbc1cc8d390d9e1aec50c527d9a521bdc1cd86ef24fa0c9c4d483690d9e26e293ecd290dee0e6c377839d13de0da436789fca4f7498410986f707361bbc1ce839905fa0bec69c8d271a4a34a48a082751a6a1b3c69186bb06962edc54d832717d92e0e1b38b82a4f301d404f5277869616ac885527593ba276c1b489eca4e3020412f526d8942447a932c4a1080e160c1fa5261a4be34948808d2b24c234e49328d0724da00b424992710c6a0b1c3c992738eb604aa938d25f05da3492209d263068d0f6e20983daa4df03e4158526d87360e7407e810105ae3492935c62d056549a653d832717110f6e2b683daa4cf18b415b5261a4c2499c3498d32a4cf499493081e70dde076437d86950ade087c018816ea4c349841ce8399174e0d1c6938329065629d2932c03b043e15bc69952638dde1bec0b28694a4c3497c6928d3905da0b9c68381651a4d497e1cd839d05b20b5c2a8800f043d49761ce839f009e08ca92dc379109549661c9869b0ed52dee92c8b8506d22dea92cc36d06f22f8a92bc79d0f6546c60fa91b0a4ab277c5cd837316f518fe321863ea4a714ec23152518cc219ea927c72d249b1d5c095524ba28e1a12867c4ef0d321c240f990cf070a4462272c18b0d5e139290ec7092439030606080c3003d49260be817b00da01ac00f51a1a3420eba923c1730d360d32922c6730639490e38b924183ee14e291fc667028a0c228e6c387049247323d2c79f0f4948f627e8aca859b053c00f82cd0631435e370860e967f435c63d49cb93962cfc27889d0939713bc27e89caa477055425652398cc219fa91bc17b0371045608c811503d9103e22584608067103c01952358832168a919c33f02dd48c61cd817f03d948be0bf835ea42f051490b522d85f64772861d0c30519) (ReplayFast.packedGroup 6 0x9bc996531785fa4c5a923c373248d46a60f891a8a413080490451078776441a3dfc7170f7d4cbe0189054a3131c7c8c4503d8a5240f2996c07504a716ac129532b899a10ca994c10b02790c1e3318306a64f095c97453258032003c07a81b5015d4c8e2ac85530b354c8602c83f0a63f07740ea81baa63b161c1f9531b80aa07b298cc48d09263c5a79dc3fb1e754c5e86a856f08254c560f181e1262718fc16e53118a5a031c0f6530f89e2462a986c8050fd94c2e23784f51e2127ae1b1836713d5489605d9225230d4c2604584d508654c1e0408264a60b07fc85d53038bea4bf2980c85b240214ca97ac70f24714b8e31a82c69b77149c2968dba946f28dc51c47f38fe62112934d26916e9426e012909aa5531b3c28b430b86160d1a948c04f006203e420b8070a4971e34108854b0592169c971522d805e4a428e0c30b05b6005496051b385c244028b8c57507b945060408262a27b043c17d91b3245944a608782fb05ba154410f50d981ee41aa868c19f013d431e06a84668ca71ae432950c3877612348ee9081220d41d63278c9ca0bb1f2c3a69298a09f0f54906809ea0870fe42314dcf8cc61daa2dac5b504c9372601d91409b7703e42314db383f21c5c1d790b31e65369e90683d09b3315d401f90429b0302f40fb8cfda3820382236c3bf19fa04242364d6b821e0b72698cd3122da364a6a7c7131a9e14ca6adc5270a5213d427d8c749a9f45fc3094cfd898a4aa264bd279241a210a2a1c5290a5a431a1f3c0490afa0f9a236c7ef0e690fa68a386828073150c6d380390b520fa46c0846d1b76325c6d984c5090233f46e7863308ea001c00184251a3b1f6c4214cfd8b521fb43f787df0f8e10940008842992f11b46dd803907d236042958529079243446a792f91a3a00b4247810110861f2c3ae8127033a35aa39bc54f04c911b601c85c321850fa601c85c30dea1bb4293852907d21b3c28943e987d236cc6e780390b86150c6d386f50dda14a46dd86cd0906131435c8c9687d314ac29484792252003c83a41a38e6e1f1a01cc3e919fa3724295852908da36cc1e490d125f211e48948d4f1a3a003c07e80150aae18c42a88dcf05da43646cc80391b7612440d1852d209e36042b4913d07c2314a01cc2ed0a4e14a401c924b0a2614546c086b3031e15a432c9171102d11b61f48cfd1b92149c2948dcf0c6611b46dd80390a2614546c086b3031e06dc6b58569090e347417a802d0e8204ba236cdcf0a8611b2419c4c5090231821f4cdc91b9e20cc6dd92f507d24c040b28d5a87d34be46d986330a86369c03b85270a5200ec2b9905d1b0200ac2b4848707aa1f2c3e3874d103a19643598517031e0fa4134809ea6030bc46b552f581224a2e29381db03c614a497a524b8a5614a4249848b1b0236cc82e800f08f120ce6e785431b4e01dc9808833251634740cd809f0e921d64925530180524a2c68e48339b9e20cc945c5431b9e4be46d9846d8906369c37a846c906709a468e883321f23602419c491033620cc83b8d4f0f962d943ae8db30206049a925c0290336124409782f51ad54776137928a88ff156c23f45438a5614a42a18db30a5a477421a801908f147762a18db30ab644a22a1c5290a5a150c8638cfc8a87076c0f1809123ba06fc9758dc923ba36ec2a181a30a52492c6b552ef8a9e087a925c6bf033e28fc2378a488a874bac2a191dda5d6430e63786f50dda1b3a854c5290a5a02342df84349997004c0564c6f8a4e14a42894b658a5614a497747e382561d068b886588a871bd437686d28347149c2958543034631b46dd852b0a5213b463543e9827247720d1c54303461d046c083e90a52149c28a8d5b0dda14ac0ed813921762e7c60c832d15751d06019905b2261150e2958c5e887707cc873918a87d310ec68e41a383460fa418f86290a5614b462a852718da372415680f7055e0a9c5948cfd18322d941378717215202fc2fd90c287d3149c2958c6d063e0594294852b18d60fa40fb852d0a4e118c68e840d097e360462f8c7109da14cc249870f24950fa629589848347149c29684670a5614a463585270a5631b406a85270a5a11841fc806f1996068c68e8025081a10046c08d99008e019439e87430e5e1f2c1f4854307a610ee2498dce834731bc389852b0876068c2768c5e8347024408e852b1b7606dc5148175034510ee293852d08c201bc66583f918de03542958cfd18aa1c4c29581db03c617d430a8835102a10ec8c584eb09e206fc514443b8e2617d430a88350fd2008c0e481f30fc610ec023807700ca02643a3874098df14ac63752ff8e2a17d40fa90e5a1ca0eba97ec71321ce461a97dc7150751439687287b8a5f314ac29492f2a5ef15cc13f91dca5eb06e428a52f3822211e2978c57304fe086a977c3c921a14bb60189140a5d714a429685b3085928de51f84ef146d4ba6357818b06bd4b9e2d492a18ace4a82852c36305da42928c8c05b2321425e38d9096a5cb040431a82ed0256436e86d82c8a5c70d2413252e18d26168296fc2c90f1e4b0a96dc58307e511b623684eb25b54b7635184e0a5b713842628c60a5b316d42f352d78c52179a96ac5b308614b4e2df8432a5a314ec23052cf80ee026a0b5c16b02ba07b2966c51303021472965c18109d14b260fd81b8a58f063c2b652c58d72))) (q (q (ReplayFast.packedGroup 6 0x50caa26ca9d15660ca454246138c26508a2bfc57f0ade167aa25cb1f22aa2c3aa24d155155d511e588832715ed51165618a9f06522a1a72bce571e8308f47a05433a88a4f22a0fca9f1b662afa617d41f28652efe617832b177d2a8e5518a8b06522b4a80ac1f903e626aa41bc3fb2029184e41b8612960f2c4c4e48367160d51162b993c48ebf08241db404980921d7aa21d03f229d3b967708eed090e3b92a20c33306562bd2709ce13092612247dc4e139f5e122c7d44df38c6618d47094defa88237bc6f984871bf55106a20849309123942a20ce45091638f2a1fc7c10f9a1092a1ec6330cb150ee2bf856b0b3d47e68fc84c0a8730ccc60653ad978a30dc9d68b5aa3cf00ac04d411b8c8a046a04dc5ab04de01d48f3809aa86750cc50a5437865236ca581cb03141e2c3c1b78be2a86b1c4c873543397d20dbc58a543189e23182581d43106f60d9c5815431938a0d94500542f82de0534260542d86ce0dec58254198e2250641d7542b86de2f9237ec6ff0dfa50a608a8478a84f439c9c54f119e22121c78154258de61bac3684b5d97e209245ae54238e2a0eba309c7150c2550869c4917fa2fe18428cdd19b23093a761fd8e9ca3271c4c8c9541fa83e281c1b289cca83f0dec1b38b08980f301c1b4837f140d301e6038367149d472e12b922e8f53488c3d491caa83b50741b4837f1415507652a836718154d3e387934f25e9110609182f6869b16dc220842c860f0c1c0e5834ca43b192427c921ca8370db45f254199aae1a02a0bc977070a2582a0ad0ab24752486490892306e625b2a09c36b06da2862a00c711280124861b4837f1241496e325870503ea0cbc92d94119aae48e2a07c1f90a710a0e37986eb05061b3aa06c5e10ac11b0640f86c0a8171c3c33083e88237046c23e54098272448a9efc2cb27be0d721d5c66306520eaa9bfc04926fd501e0fb9370926724cc1bc837f123d24ce499837712d150161f6805ca50f002c943540386da2802a00c70518611f661b58be287fb1f641fe53ff942a2fa41b98c30a7f74fec51993fd86d2280a9fdd39106ce2ffa9fcc369140130b6387871118590eae38883aa8187030c02e53f7870a30ca9fac58707dd182e2a6860aa7e70ba47bb4f739f4e3b7c1768f72a7e30d8c1bb83791419182e2a7860aa7df13dc63a53ed86ee0de452a53eb8cc2212a612cc2518622e3c90a8a14a7d316dc218500fa01e0fec7fe53e780fe01f40f640d38016003406953858cc20f849c2849e8b7316e413153e5857a485a9f1c08903d94f4681f93d1003d4f8633093c6a7bf077418c53dd8c9619244f253db80260fca9ecc4ef17414f5e2e48ba8a0d700dc835534d85a64d329eac225247d1f9e1f087e70a714f4e2bf859e8fcf1f9c8db53d1826605ba342c3370d093cee27c8f3a909707c41bf884b1aae4f0a9e7c5570ab6182a3d5c7ab071543c60b9836b21e14f362d785e4a797451c34053c98de61bac36753c7a4b21a6c1b988570d891e9e923837302e61e9a9e2c5af0bcd4f0e38286490cfd4f061c289c2a70f0c849c353bf836202d236dc32901411a1616791b4887b02f421e46818d0a1b6c34053bd8cc21a0a9ddc18108f94ee637586f906861a529dbc18103754ed632486c4a76707cc49153b18cc6028415e83e9108a071c3ce8306a75f193c3258acaa75b089475b535d8e1e4d729d5c4f916614ea688d84e8a74f3144624864f17354e96642864f17514e8e05f843d828a10f29d0c651174d4e7e325864914f510f61f0866708793cee1bc93569e6f3cec79b539d86fe27328d2c50f23494e6e3878538a733006400a80d2a72f0b2c83e539582aa0c729c9c14509392b5e3878ad6a38b1c2427c918a887b471421e539189fa0dfc9ab538f859644729c6c4e709c2061488d4847903e211a9c5c7130a714e26389853086131e7c184538786ee4d529c2c1cf08794e0e82f910aa7031afc35d8fbea6ff15f41f5537d8316060c23e537b82aa0c6a9bcc6490d09404e72b900307f6404a9bbc79d061106ae34985a2835306a40e281aa8a6f1c2429b537580ae08e29b9cc650b9231a29b8c70f07d14dbe2e48c22a6db1724621536b83160d829b4c05b046d4d9e2e48ac487570eac9b2cd570d0541d632590748953016425483f4a6c73c1498c8f1ca6c31c14325867e9997002c665535583f24d523f2c7b70f3e48fa3ebc7d70fc91f663ec8538a6bf124c972535d83e60fa29adceb11cd60bb473f5359821e0b6a9abcf3321661efa9aac71723361efa9a9c4170a7611a29a8caed1676192c59c52db803202b21f4c3e90a7102863318682813b0284000809c80cf009c033473f8816014496d406780ce1cfc41e534fa28e14e29a6c17f06b94d2e424882e8c1f20ac3075349810202c2236c07708d94d1e5988b0506d22c429a2c6510c9e2d129a1c11305b54d060fe81b8a67f110485e533d80a20fca99dc63502020b2299cc10125c54cde009826288db0844236525d84e24972841c56721054c0627693008ca71594329424f85ea093a838c56520e141be1b8906ea42b13fc90a453786da14da99ac56707994c5608b9314a61f07cc987522583ee489284bc39b212d4cce01583d4a663159c834527784da49da919c2052465474e0fa91d2a26f07dc89b518f89ea463a29ac51f0a6942de1cb90b6a65b) (ReplayFast.packedGroup 6 0x29ac98b8d0b020208ec106839b073e0e6402280251a6222b46be90b119d2331c39c878124d609a413a82511a7534c61cf839916a20acc3168d7c94db0d946ae4a6b84760e741cf8d5514da2d346a3830316a229ac66bc23b047a32ec9978d7c96a309d466b8d5c969b08ec1cd839d1a6a089c6998d75198e361c68583c10206122c01482f3169a32ec9768d831a6235725a6c20d008a493a536cd5507360e741cf8399169a2d441938a6c8e7f10fc39f4d3f8052066404f4d3187360e7469a8d331aea361c8388d0a9a2f0dcc5f24af795ee2c441948b2e93ab06e40cc89d499ef052c1ce867526f61c0418e833706aa4c521f4c5fb2745071e387832b044a02841f48845038e4dda662d40d0d9d2d965138c6909fa318a32bd1e524f114ae29580388a87083c03a872c8a5714ac2a18dbf04fe41b22a1c5431b4645c46bd852b232a33146c9856f0ace16a441e87c5104641b410f803719ee01dc1348567004e149c29685cd0c1a431c97c4543a2e235ec2959195198a009c6c98d310ade0eec854854325d634fc67b8dbf041e01d42b3883d0f821cb45b290d31a2d14ae8b88d7b1b5e0b84293852b216233dc6e185691a964ccc3e3881d0cae19e420a84c09b5f36bc6e1403f807e0f62024c20d009136be24984871b5e345a97cd20f107934c6295852d008a011c6984d9387f214ac29683fb007253346c94dafa5f236baa68c487266645d4a1e4b65820604045b24d4b8c6a18cc5b2cd4b16ca36ba23ac103091618cc23a4f8f9f1e3b742438ed69f1f124c2448f8e860f0c9415e86630d360c1c4229360860f1e743d18306a1af435c36150b3a92e42cca1142018302080428681bca42313cc42d47fd89ea48423fac7fd0fe9533e0fe80a9037d53362c183ee830b06240c254b9805e52e2425c3291095532e18f90eea993062c357835ca98f0d1483054c58b0649c2423c8470cf5530e1a282b6830b061400f466583161992a60c6a70d561582a5fc4a11a1d454e2b49152a97b0a449b4530d80760872000c5250a42000293dc02b295e1f6c1e845ad8c361c02213ccf3261a33b465b85570813102493d407b8a4a148403d85ad084d52ee2aa85e682ef52cc0bb92c48843128423b40018fa21cbc3ef87c1084200041e854af8a4a1484a57530d99e633549368ceca58b148428f92c4a2a7121c1e9915308e31484291863308e1140629085230c66120c280930d08e11406290851f0d72120c28054b98106007aa5bc015223552d62908523090e18cc421915308e152ce29285210b52107aa58c5770b3d52be03b842082ef1f344014079a0be01e412a81770e590b1e31d82c6a95b16a421254ab807e15d41105203a716480c24f54a98d7615942e554a78062013c03854a5873a19bc38052d3811a4b4a2cbc05b2949164e2cb85930ac119b63368694a94b163c1f953a78aaa153c2d04b95a74e4e845ca864b188d4e8632493a08c7b190431e8700a94731a45ce864b18cd2a962c28238869f2a941a7541183ea1c44a0883ae834f07bc1c38097034d468e0fa91a2a2331c2427c86510d3644642985159817e4562344c7170d11528633586690ac150362ec940c86831c8c1a09304a93f1c848b786690d2916660fa8598a6974d2ca3d549d8b923f02a4dc3430b45468619e90908b33468407045958b2a1662a4cc03b0431525e38992408b33166405b47858e1a02ec85c8785216d525638692411022204c424882b0cf6524e3718614a92315a440b86350e8147b62fb80bb23d9523e1f793f5290b162c38053afa75e5212a40cb7b2901408e240848d2045523609b8131073e03340f6817d238d522e2aa8238a9131a843665487a8de456c9b15485974e2b243288ad8a907443c14d51d1a3a20c7202ac05507e151ae2fb947a97cf0db41bc8be6875b07d41d652518bee51ac928548198260d8c5fa547f8ca213cc7f3547d8bee0a3c3c2947b8e1a1852a3cc4f308de407a372c525072e17ec372828ea8e317d43868615105e20d43fb9470a8ef468406f5475829605baa39c1f5283151c63f49384a8df515480251aba356038a2f2c54d0aaa1792a36c16521dd51ae9a58614a8d3077c0de546780a201c29b2d365075d00f601e83d8a8cb16ec2165463867e4c12a13c70d284d518610283b6930f1a8c4c3519b8e221a260fc919a825f165c2c980b6825304bc00181288b3b15ac2aa85b10d12167213cc27925b110ee389843a93530da44d45341a59a4d0428e545f93562a9c1b98a9094a70da452953ff980e4ffaa2ec203027249240dc424f8aca093a838c02920e14276276909ca8031c3ca004c2d8e1a30b28dbc5fb236d1a163388684a69b1aa49a651a58d4646929bdc67526f54da62c79368a67f16dc99f4d538422354aa26c69324bd41e61369078a3df0e7c8f754458c121804159543ba88a5134a1d8c20a89b0c9c1998bcea8770cac5dd5435a86a4e2a5e3d44d178e0cac1998bb8978f2f1c1938c10a63b111498e46198c3250ea82ed05d07a1516e57c822515b9516612187710f6d515ea2b89ae97f7307c5fd8367145d515e54a8367153d50b6588942d138d4b961a592e4900b20143e24e9789163a5aa2ad02309123c72a29c573043950ce3109432a8a30ca454454338de61baca1986ce977f2efc193833317b5513e1b38bf88b13162411a543384fe)) (q (ReplayFast.packedGroup 6 0x14c245ac5f50bf622d2483c525122e0e4c47d83c5079223c447b88f929a623d484e84ed0d3a23cc9c488ffa47620346e788c88a63245c1c988fb11fe241448389030a3e4274276869d119614c43318815103617dc458943711c953b61e283c908a2539437c91f8a72b0ccc8cd51b98656501a821c3f9002e0044821939503ae079415583a500e246e48c254e5878a0f1ca72530f8e1e4c3aa75c70d24a1524e1e283c90cc2524aa68c33b22d242423dfc379065e1efa460c3c707921dac92c869929a122e61e383c90d361a6445c8665118122de1e283c90cc2198c45b47e78bf61f9aa74c3332721457e3939304921f0f141e486610cc6243a486c5230a422432480c37322bd232e1e283c9119648ec48052f58e1e0f141e4867f25ea524e3319492a9cf0d641ad81d30dce42ea360c6c1101d4f5619193d482eb0dfc0ba51058c764412a72c0c70895538e103855300221ca485d833f043d53861c8839711ca22caa68c9130cca23728fdc0bd017653421d6d1fb0759537e2fb8906a9bb078c38048b7916e48ec45f5295863e4522420c5690c6a0b1c3ca884125294416084878f86960b243c79104a9b71f6c21152eb82fe0d625c1d2eb17055366306843708d1342e1658317062a1bc468554d7a2d2368aa6ac5671079534e2fb85f529a322bc9cd88eea98f159c13785cd210220f2a51cd7b0749524e469923b122151960fb80dea40313f40f98709231e48048c554158a164b728abc70d017a17d48ab53f183ee353a9f1c20506760eda9dbc33f21dd243e467923b121d4ec691d88c8a75f074c85d491b8e1e14c248cc4bd08d1245e48b89190e26246a48bc70d0e1e245a9d2c1ff076d23969d288e4a5bb0f1c1e492dca74b0a748b553a3a44614dc2fc490ba74613fc27e890aa747220427c8882a73f3f847f284811f9d1436286921a874b007400b801b00220e929cdc609078a0f1c068844aa72b0f141e3860108954dde478887f1fe3116422988ef11ce3fc499bc4b111e53fc690d88f507860f141e4846f07c2402c7f8848d2019486e0c0921a8daf034436b4ef583f604e40de425185960942779c56929a113167798ef7098a3bd209ac17b026a06f298bc64108ed46de8db8abea62b07ec91852eb86fe35725c1cd5d27e22e0a971c1fb276d4b5627f8a2c8d970da490e44d98e02136486346c98d961b243805215887e4b528dbc9af27222b123ebc7d7236d071e33181c6993b0cec9bd4c9995722b1453c9215135d309e112823a98134ba428c4a539476309c64c9391193928265298a0906fe3022529c36714a503261cf80c9011607b2957c38517d949fe38f92bea41f441c015920ea4eb00b41e8527384f6450212ac34b24e60952937c02d091e4602935c25705352dbe1958b6ea49f07dc9cd522182964dd28fec67527294686266811a9b2b365496147a5840a51d215ec36d057a48843d292169b5f045426694291b5e12942ad91a0a37f09d482b50d58ade43528d5c43f2641468698481eca1cf16ec2698432a1c710fc2cb50d19af60ada863c63d08f942a60438443085d166e2ab85510b35414e2699464a09313540d785149dcb18b42d14e138b0a1dea6e1d2b9087e414c6dfc00b001a4a3c1f94daf899a11f25e8c2e1275d1ff63fe8a3290a73f9c2498fcc8ffb1c5c8a2880d09f6458c8b28eb91b662cc45ff831f1b7e2f441bb8ba9272e31cc16587fb218245248da82230de236bc1ad88530316091c5b68c79051611bc37087fc9b7f20643de8831158936be1b3835d17fd368e33791a09b2713ec6d94d8783ea0dec04b91aa9b070b2c8b34d7d84da174482491049af71c8ca634d75a82a41f26aed27527e2504c4ff4d5580ee43426a5c0fd08f9351e24693329a77020c94642298f1a083431a81010a961cb411492e29a7315bc170821e839318fc16f40e3852e08da06ec0dd0392038a698c70d0f6e1ee4424882b29261a0a694c7132761342e0ee835c82eb1c2c0ba84f723f933a6200844a99af08f43414cc78d4a43b2104c723041242ea65dc2350466155499b4cb58e464c125d8d17f230d2d467f6826f1eb50c1e1b68306969b097c04293e29507089405d85f710aa46fc0704a6d8bee29ae38990e7292d276e2678476915b384c7724739a75a2aa231cd39f14fd18dea5193a127490e96472801e874711bc7db438f8e161c4464242c782120b1a162c2c516620da458242c586fa0d945ff42c38ace15a481442518cde0c62083d1f30371041639c8d4704a232d411d839b071e0e741cf8399115a355418189d519d2276c13f827516a235746c18d3b17620b8c93b83a3074a0a24143877f0f220b0c1628107020a18e431b90e293b70e6439c8d47047622b46aa830307360e7466b8a81150629b452c49d584fa49fa456c7391a8e0e7c1cc93171a16040445682e11b0e18d44ea82b101ee1ce46a393171a16040445682e11b0e18d44ea8d5d04a21bdc37781d903c233a40dc819913b60d2c69d8d291b061b3c35d82711661276e11d839b073a34e24eac7391a8e09fc13a827d16a2360c69d92df19d122b698b8d0b0e72351c1cd81d903c222b413e8b511aba06e467482e90332276a456d06d1af91ce65a692af1aa909465358251255e351a128c39f0732094465d926f14d6357498b8d0b073607640f0839f04fa2d444ea8ce884a3) (ReplayFast.packedGroup 6 0xf241e381c511ae19941fc83c3078a21fc28a930f20163fdc7278811008e1f0c42485690cf5007613381c5078a0f1c1e4801d11ae199428a8439029a12b437484c6803b14340fe8267027e071400d855d11ae0e6c8f5817f003a09a413180c520b2130200ec13f038a235c91581fd04ce157c00e83c50792229c26080a9247645f409c82da8a1b099c47d83c5079213048fc923b0cb623dc43888c923722252263c13f038a235c35286d088731304133c4b111f60f0c1e48267072a23c447788f32736114c22688af11f24c8c38692511ff2123429d901c84cf099c1cac8f1206221b2133c2670976239a133c26707c223ca133c437027e505448688fb078a0f1c1e490091b1a14ec80588f110da13d426387e91fe104fe47e813f11e213cc436413f872a21b434c813f11e223ec324881b0a1a14c413384390e0a149436288570f7e1daa40dc53b1b811efe25888fb0cc223ca133c3c50a76404209fc8f111f61924382813f0a6214940e283c707922374a70890f0cca244c34c86c510ba215c42488c1278617ec459826711c90e561ca87bf29c60e923dfc37f11e223ec32484bb0a764ddc9919024872b23dc09fc7bf072a21dc09f8337103504fe47d813f11e213e448d881110921c3c430867a90ef21dc47283c507920e5491d87bf11f623c409f84f91236204442488610e1e22fc91c8333111921de1ca87bf11f623c409f84f91236203438785310a4a21dc1c8887b063e206c44088b9115217ec3b5488191f60e5443d8877066607148b4889105964a5243dc87711e204fc43cc4f91b6521de1ca87bf11f623c409f84f91236204442483a510ee4f0c45b8335103521de1ca87bf11f623c409f84f91236204442488610e1e0c7c33d881b878a0f2491d81c511f6196c33088b711b60b2c8da439591f623c409f84f91236204442481c5072a231433193c3065622421cac8fb11e204fc27c891b1022212440a870f0a6214941e383c90cca23241ca866327860ca419588e510ee206c34c889a90ef17ec44547bf91f623c409f84f9123620643de880d2182204442488610a6207142af801d078e0f2417087bf11ca21dc16d88791156231433288cd219e21ec8ef92ea90f3198c19293c290ef23ec478813f09f2246c40c87bd0f7e0e94472833b040a42ec37494d0827f218447881c511f60f1c1e488df0cca2454276891b1022212497a813f11860cc4450413f90c223ec47883c9078e071446f8665122a13b448d881110924bd418f87f7292614bc1e2887711a648ec48884c108de407c24e8517082e04fca04487786562282430c8fb10c223c243ac5f528f514c647888fb0a62218632488fc8a6314c447b886111f921b60e283c70792235c33288f490c323ec47884f912362044424870f10c24e6c298886d089e22bc87588f890db23ec1e283c923f2196c33d48618a6223c40e288fb078e0f2448488d9120a199427c891b1206204440687f710921fec43088cb0cc211bc24e81cb2249218633193c30656225a298c53107f223c40e288fb078e0f2446b88fd11de1994324845311ea4c8c27986cb8a764092298c8ef089a239a286c3c70a7640621c9c6a51e790d3e7e684871fbd0c1e1998db284cf0ccc44e41c591f621841e283c9038a099c28688f111ea1924183923b11e614eca3c430791e221840e2826711f6143447a88c90cc6241c99b4267838a099c1e1886111f614c44408649074a0da41e4913910c2099c1d2836911f614c4440864907860f147ec8fd302c612ec71c83fb10f9099e9db886111f614c44408649003a0f0c00883c9027a21e41b69138838b099c29888fb10c2220c44086cb11ca21dc1d2864912161c1434d8393060e21d41b8921d0d8a07141a743938a6223ec430888311021b2c4728877074a092443a830785560aa444291cf10d9099e47b8307243621842af834911f6007400d855d078a0f2447888f5122e1924365909d11ca23cc133923b1ed60b7c7c8834b20590c1e1e383c90726144c96586e711f6218447888f70d960e9400e83070296518c19d9072860f0f1c1e483930a264b2c37388fb10c223c447b86cb074a23241839463117922c645a94df11611b2e34d81f90d95241e47f87f5242121861c988fc8a630e4c298869b11f914c61c9853111fa13fc4784531872623ec1e283c911fa23c438283730c921b1442b886121821e8c3de91a911ca0e9445791cd114e0aa4155887111f222548fd94d3216e4ec41c988fb11fa23c447987050c92148c9f0439387260f2481e887f07264b74275941511f623c447b870f03e6451440790bf21e222f48c4890687270e4c47d853111ea148434e8dcf0fd24e4c34e8521072623ec47884f5270a116447c93890f62216c25788f2a70b23c427a83c50792239c25888f308de0f8429d900a8fd3117c22d88f911ce534c9c487f90fd24e1499b53939b9e10dc2988ff191e221fc2888ff123e1373e47a869d0a4214c41c988fb078a0f24477939b08a622bc47c85f70e1a373c83153898e1a0f141e494d31036373e3308663276223ca298c8f511ee14c46e783a5055645aa6e7c91711f60f141e488f1213a23cc91d94371191245e27688f091ff11bc9c94531922e0e4c47d83c5079214c447888f711f2534c47a8871213a147c276869d230e23fc47949079d720e92298d4ed120e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2a683f28c774fe45074143866a18ec9ef83190dce050a2d6c6270b59236e31a85650d7616ac32c883920be1e3412a44738206122423948d98ad2123435c88d78346210a46ad3d91745234e04b922691a30c9469448cf817622d20d3d0bf034d233602c931a9197062c35784e508f60d72464c0972361231e04685bf04c523160fd81bc918707ec89981b89183114c22a82b8917f3e847cf84811f3122f6067801e917708bc8e8401180224aea45cc1fb03ba06e445bc0a3014e222a45ac1f7222922ce2c2858300ba007a458c1e319ed22be35186ce8f171e2c42848ab8df21bac34a48a98b0e52123dfc7bf07710046008940c914f0044a5c48a18022331244fc011298106160088184820f0044083489d802247ca2cac0110b2904be008812e91370044a4f48998022528244bc0112919225600891ba91270044a21489180224f42447c0112491030600880c0859b0044166488d8022471a303c0110c0d17f600885fc816f004405b414f8022053a445c011207d158600885608faf1ae42a24749a0561ae43a4874d103a20a432c854910cd0f861f087d68cbb19742a548858ace1f0a441c1e129b9220633191b890ff0e845c1487d8e1a4ef243dc1f921650ce605e91a284a30ce412848778e2e503a439c64113b521c62b48d468f4b0cec3d2486f80620872436c3ff1b85033600880cc90d71c149bc486186c6504a36dc7110db5215e38e91d6906303dc056481b82960c72400c28520fd166605e85988feb07d4a1147f186660f1a3f4c1e505351efe3fa885a8e77199c48347338d461b42362c7bd23511ab639390ba8c0b181414d46658e22166231dc6f10dd24ebc1ae41418282490a050c70f014117be00880ef28b9178e25091908b270d741ac85bd2281146614882b2898f19ac2c8449d83ae51a21c9c39301a2031c1a281650562075c0ef827d03710e4e25b859308a61274300852d072605941a28343063e1a2c84b85150a32131c61283771745146650889e107930de451943938b26113c229849d01a2033c06383c9068a0d0c18f816100e2003c28c83930561146628c84790bc6131c5d18c6318ea31b4091930a8bc728449aa8a2c898f178c6d98d9316c90f262c9862d088e113c229849d0c02034419e80cf0466031c2968721068a0d0c19e831f05620e4c263816507924c5c01f93ad072b0e547ea44c783d6131a2c9c6010e4207ac29684c700220cf4300862d088e114c24e80d1019e08cc37885910b261a7c28a916f0da9007e008801e8b2718b42278453093a43cc28c834506860c7c0b283d7262e17bc31d859313ba2e245c68b9124022e2a31dd487175917be28c85ef27fe31d463f947f18c517be2c985e39836308c5088c17240230622c9cb8326a9157e00886a90d5a164a2aecdf31c3618ec72840498afa01222acc0272105154e27a84ff09f632a2286c37317211276221850d0ab21a9c1a183450d5e0cf418f80c703be12fc0b68165092a446c951851d01a2031c64c8553093a31a46319391182d154e2ae85531aba27845198a03223228b22a9cdd900c6154c6c989888abb30f46068a1b1d722fba2acc4430a1a077c27384530a39154e4ba897712da14dc4b0453183e607c40f789748a1b180439081eb0a5a1a8c263c68b0e01127651c89d9146a27dc4d889e514264f5492b8830892b13a427186a30a3911a6234837906ee28fa234cbaf06fe279221ccac713622a849c88aca879329e455c8ac5157e3cec54f43c78e2a43921e2c56b0bc50f0e6fe8f2d07f63caa1cacfcf07f638d2133c56907a5006e1a293a48023006c25e801084130f846f8401191ee0824008868883270fec7d840118022064c00d94d70729064e133820903f24e2c409882b0e2a064c1d08011056e0f0ca7285ef0c290f0e0088267041207e49c5881310561c540c988b10c2900460c9801107f245ac00d84bd0785099e0c9916b003612f400883f904ce368c8b483c3a7360a7c23443b98cce23fa1d2c35f05bd0e560c98209113e0c9c4684193803645ac25e84b704120e4400882ad054245a46d182670a3e07e438b919d281e203440988190bda1ef41ca886f1116226444791d301760c840a2888d0e76410c0c9813910e50e5610483271191099e00d84bd0412227419388ce8413528c00d401785f651d2008c011097a006a008c2090036005c008826700e2224c47594a3003623a418f832d064e22ec463916702960b2ca0488d51d7221f2104c26704120c7c00d8893118e080c19383a50e4642ea104c01b097a082400d866f063e154c2ac8267112623ac8b38da3065a07e48b488bb05962354153859f038a46741b488ec84cf12fc00d4209863e006c10483a4838b1c6434a414383aa42ea0a0c751100104fe337831a803b193c1979410803700741fc8267038a23ec00d83b9078600441e383c911ae23c443588f710da199448b84b511e60e5433083c510e207dc29a88110fee1fc409f849d10fe1454057814102863fdc751802b012e024c399872d0e8e1f047ef83d11a7e15a424a43c5803a12d41ca88f304ce23dc436891711f60f1409f8811123504fe0e288d702fe04fc47d866104ce23dc43689170e1e23c41e487f70fe2212447f88c9271e22f43278fe30cfe0bbc24a43c5803a01bc06a88fb096a23cc330839504ce23dc43689170e1e) (ReplayFast.packedGroup 6 0x3fa41378f58857f0fbc1f8854d057d480607b943b1d123d4e900827104d63d4a900cfa504de3d3a8fdce9d1eca09bc80951f98a2a22bc28e51f3843608642a7800d0861341e2168d07085d137613490f901f618bc31082af0c5a03ac07c82a701ee117c22e8d230736137418f816b01120d5c13185290aaa156c33b91a3094e47be74e901304e20e5226ec2691a460e6ca17803b203208740449204895b0e7434284c10cea4dec294859703ba12b426e847c96df2a5455f8dbb153d23364668ba706662dba56cca8f154e0ca456c51eba0b20fc28efcc3d1886286c27e8c3d22aa3032447c203111e453a506c36506fa2832162c269058a2f941b88c2297db0dec1c3836f17d9475e02e889ca39b098412f855527b546f68de8c1306e22f8a8e3c71b0d9d46f61be836517e946ee0608912a3730dd41c08383143146c66318db3182d468e60686891879334e84e91b48b83124c66941e78b8215820ecc1d903ce05ba8cec08904c9460e2b585e68fff21243ff50cf8ade42b284bc70d0d0522463878705195d223e09d88908ddb0e6c29486ed219d03b6378918281cb0394076802f111e028c84b51838b8242728b7c6af26d545b631e911aa2d74644207516980720fd28a0c057046507f60fe81ba9097198c42544958076410424a513183ae351c8324e9d9d323a746f1500b8432086c005900aa24f052402e47a9935e1ea454a5125866e46d288cc701047144560f981ef128943ce24784931ed53ffe7ff9026a1e3123c5c650e5971a124c80050cf8d521582863c4fd13c143162ad8264a16f00dc9a44e9f9d3e3a6c1fd8de6a16715548334ea78912124c75350a3822a446a734ce651cde121c734509fa13e123c2488faea13f3eac2498fbe9e1312347734f039e0a37dc1fd8f0a9beb3c2478183fb1be9427633986710ac1425e44581eca0ff09942ad82dea0e716ec29450678ab619da821c54f260d40fe5c68fff892612447ff503d8d161a442945031a4e6153c856446d9e5e3f947ed8f7d273e01142364f9b83ae07946a3816e895738747cc83fb1f35016602c84aaa05b10fc86247418e8204b27b2cf611eca0fec70345eb8bd61a7c2b0502b91321a5280fc097141d40660ab815f03d940467ef86f10389164e040859304bd02b603f80aca017153411c5009812e2842476c07f277d125624a8514898b3bdc26288ed18e93fc67198def16c93f7e38c86ce9f6308e444e814f03d93cee37886e70d29059e79d8167141d3cee1be837b14453ce60da81b103d93c6648a909f0a25227e44f837d06f628fa44fcc2b070e284a3fbc4a11fc1059e1c38c1282b3059c0ac896c8997059c0ac81ec8937056c0b481ec893325b405840f3810602c2073c0f301ce07b20e5c811101a1fdc3fd849909361b7c0e584ca886b227c21a4f15811607b2788c89f09c13c0617082da9d4718fc16d4581a122368c2c085a08c3f187c9e944358b7610d26fec4dd110537ce1ab82649afb16ac6be4df1a8b20eba2afc39b0abe14a26e7caf3137a2b9457894e914ad370e0c3801e9b83060c00f44ab8956482a6ddc365233d36be0eb91bc9b1b0e740a581ec9ab74ba408d4d47826604ec0664d29840603140f64cf7866e50220a1c2cb0285149e27f8526998b033414d48c78522231a654c43f22d90b1e17382c680af015c02981ec88e718cc2394c97a29231e69bd847a98df15a48c14c2585da4ce25ebc493102e43ec13341ad922e06b40f64b8d971a2f5c78a848d1e012f5e24084831e0d2e367888f18971702240f64b8383fe45f2539cb1b26da30fa466ca8d14e62e9c1948a74807300e446648a9807222a22d6c0390b59032601c80c889b300e426c4b4d8072431a565c03926291b2601c86c88ba700e42e9416b807205aa51ac0391699072601c81c893b700e46d74977807250a24bac0392625225e01c889692db00e49f3463d807218f24b0c039291d013601c804c8b3b00e42ce491b8072529248bc0392651245601c90968c7f00e431f4913807248c208ac0390229240e01c91ee90b300e442c47018072449a376c039214514ae01c9066821700e4085452980721c020f6c03903d9149e38293b4881300e446683f283d3160c20440398072105c6dd803883c7155c2a8859e83b715a4481403983b6244c881803883b71bb40f481db02de078c29585270a524a12489c6ed22611bd6199941c8ddb1bd437648fb84fa43fa37ac8fb226a078c945852a8ddb1bd437686cf03c631bc2954911882a168a487c56907f6240a486c27b21fd242e483821e921300641324907801608da482c26f192d240e1768f3891ff040466942c786060b1a47ec5850b3d23ee86a803891e7066c937447f88fe10d21e7c02d025a43ec1e748ef8cb2152486e48df85da524231dc63b14451b4e1998bd68a5b18b48a141e389d61bd4376852703c614b447988ef0da6177c46f94cf08cd23e6155846691ef1984386906291eb0a845b348f389d6078c46f8ef520da00e2478c331135d23be293852911d723ac63a8c7f09e6318a475c8eb09f213b463c48ed91d228cc2778a2a91d731a42778c6091d313c427e8c7891ab23545d448df8a52237c2b8c57109f650c22b8ca2b09da289a1eec57107b9239e00592a491cb09dc9a448df8a4e28b42938d5b18c50c7618d831d066e0b7246ec3d907ae)) (q (ReplayFast.packedGroup 6 0x2a6653c837915892a469fd8aee93532ee44d44a8195222a041948a9893d730bc4f58b8f06d62fa24f5c9eb06ee2e02617ca1513d6281a5dcd45f06fe0d9c54d49a9937226a44d54b7985a20d6259ac6d5166722bc28a450d8a1a2de2430c861255d2c361b38bf4961717f40f34b0989f2308a580c8af031904be09791c695df2f94508837318452b8e80090e522ba2e324e0c52f13812b7e5dd8b57183230341f48c1495bb277c5c2837f1735274608a8b4c938327045b249cb93e60dfc5dc49c189f213ec51946c18e121b048c5491586f229a243ccaf313a22b923f3d23927822c623c5d24316291bb601d82fb04311b6e045842e8bdf1bb416f445f80ae08da156cb2f16562c4459894e9138d03ee1128ae080d70ab403580fb14c1117618f868880d7117c03542af83e20eba035c06b055a03ec1578b1088af1c3c32793cb22890a9e1b98b0080d701ac90280fb055a0a9c5758b0d00d60a9c5758203240a0ab407d89c10d12052c5788363239a2c22153c7e700d6481415782ad01f650cc1538457185e27345a0891503e20ccc388865b26c9115e153845d00d6481415782ad01f61304344831f23d60ccc9cb8b0a854f01ac10180fb055a0abc1538457027217bc83291eb0d122b7c5a08afb166a089436d878b22b11f9e0359205055e0ab407d8879248648e46e780fb055a48f490287e7066607e41d787b321821eec40a8db3054e272c22b833715b921e60359205055a03ec571887915d70cb41998ba695c701ac101920501f60ab415782a70bde04e445c906523d61a2456f8b4316660da4584817f01ce45f23f3c9cf06fe2d1216ac3671a1101ae316920501f60ab415382d500d6117457192510e2e07e425b8d83065a2b9c56d8aef08ae1f9c5754d8381f60ab4902806b05aa2b8c586c68924a12b8e1a1889a80d71c84035925713820cf4337869493830ab407d8b2b0d120cb41938ae085ab481407d82ad055e0b549219239096e2b8c19389c115e627461bf89bc938327044e88aff06ce459c1658b0c93830dfc1b489c11b0626fa571c1f924910b56101806b24ae21e418f832d064e2bcc570836922ce51d40a58ae305aa04dc8dd5257868604e445c940890f321e48e2cb4316764eac6d9487986f22bc443c8aec80d7080c077806a960f1a948e349cba40a0abc15382ad01f6272c22b8add272e2c1a56ed1c515b9494657883771399226e44d9010a4931c5c8c28db30f7620544e55243a73a2d0a91ec7110e162d124e2cb2306fe271291cc37906ee27424e5c4eb1396232c583cb07238b45148e289d096670e7411d822515f52b7656e8b3328b64562918ce35047a3cba913c49309163f2a90ec13b0266007a6e7cdcf174d481615782ad01f6117c900cb2b233e2c428f5d441162e0c9c57e489b913619ac0e2516f89ca11ec8b751df844608d4380c23b0e0147360758912a37b3f3c77c8feb03b63df28dbce351e5e08f47d15027956a2abc27e89ac9fff0614271414fa47a26c2047c1dd011e053a4eed1b913ba0df44f6436586ca0dec5014fed86aa045c16f46e586be060c751835a8d631abc9d441898312061c35840bf88fa48ea036c7050cc202fc372406b80d601b40b181069ec713f450e4f41982e467c6314f2d85964492764c4fb09f226e22b8c57118ea318c27a8a2c9ceb26bc27d8ab881f718a407d4dbba36e2a7a691cc690872305c5138c6729d2318a5f6c39b03d92a3654688cc96bb123c7ff49b7936e269c19489aa949313b45244a93a29e223ca4c4a198016004c902821c941b059c0bf91bc910b011c4424907843608642a6890693ff39d41368e848493092454a437197da28344ff8371143119b67648f4b1ec6076c7b844dd808e0114796446d988250e45544361974636cc5c34049877a012207dc62d08da03ec3378721067a1a5207dc0f7055e09a407d821b0a9a08640058239054e481c2a8800f05b6117401d8fed0c5a03e487c846d0e42117c26e8f3b0cda468c899911b06c22d7454940fb88da0d0c7f6862d01f211b4390845f08ba0abc15380fb1a463cec34a8669202247340b7913305fe044c1d24bf197e2303c6dd8c4496bb2d747a0823d1e4209bc7384b5d9bde2d747034a93953a2abc6dd8a929a4709a46919011239a45f481351cd8272409a7f6c62d01f209a487c846d0e42117422b82a701d6188407d8fed23f612dc15f4fed84d243e47f691eea07f29dc54e83211509409e0b391de9fe32afc8cf8a9e9fdb47341cd8dbf06ae258481e866c9b7f00e48f544ad9e7619b44b0446d88be117422b826901ee0a9c07c862d055e188431780fb21f211b4256821b0432481c2a6800b00760fcc8fd947509bb0c7c8d144ad81f603ac07c84ad20c9055633a815509b912b61349057073a042c2568d8c89bb0c6c17c91fc88db09a487c82af0c5a03e407b845f08ba115c26e9201063e11b46df91fb234513162628fec9b7f4ae46df821c88db117422f862d055e1374900831f08da468a262cfd11df6076c7bf446d88ae117422f80f701f218b415786210c5e03ec26e9201063e09a482b834705f243e48fd8597057e129c250921d25d245348be8f1908da486c44f903f1e36409c247900688db3f8474884c51fe200a4236521da4220b1436a84eb2362486c8148f1b0926400a90dc27104da39da908ce912417) (ReplayFast.packedGroup 6 0xe529edc2b10c424ed29ecc037015d40d613e8d829d9f40d40df42e585ca0bcc1738ece85cb3bf41728f80a7a34f449df4b15962a2d041948afa885310a428a473ba47230646118be517761cec60d4409807207b420480cb003d4f4e445805ca7a304e405253cb86be0d6c17d9132a04f193ca0c4b81953a2e048139448803b303461b8979188230e400e8b929167096c1ac81df11654f0657c8b3906522c4a9dfc1391185029605580a51717222c8914085810a2e2a9dacf9b05354b6e5748b2f065e2c425c2c00f25b522265c28889174e0cac57053b1a6f61302909c15712da484a95bc10f12e927161f783f10aaa4ada0b3c1671389064e7d681931c514ebe9a38fa3033e271a8ebcb7316fa2e7c5d0873b1751136625184d8a06b40d48eb53ad915a37bc11e8eb6922b110c0f6437586ea295c48a8a5ca03f3cec8e35009a01225ca79bc41d0dad1ea611e8f36849329bc12487a892e3407c4b853aba73e3ef28e2d1c516313ef6611868918fd1af69c08fc50d7a3ef29cfcfc31f821aec7d1539d913e2722585c66b1615427e7e082711d112b764d78097127d24ce2db90b482a7054c0679404924724cca0b892285670acc56e493b927624741bf89469e13427c7708f091dd94e6e2d592a0a72f3d442b3802b210e3c8684083d095332a6454f408f83ca023a703ce07047a3c829c4c63f05fd0dd69c48aa706ea29fa9c9c9b5070e2b529c8ce8d271f3d5c1378fd08443154411053479f463f0413882609d9b0bac17a8ecc858b0b149a3538987060df453a4ca7a16e00dc66244f789ee329a9c3c01321cd4e16a1d903905f645229bccab9157e2a7c6c989aea6ef25b4057536f944e305c1b38bf6a6db18f423b4921924226329b5ca79152a26bc5628537157d2bf657e8a9d14ee0cbc5594a17a83a285a9b3c03b28a54d8e00a9322a693289c04b8982a67b24f404b89aca673172462453378e02117a990c597264147567608e6304de3bea53eca8b15a60c9453e4aa1876e17a2544ca8915420c8453d46ad840a1ab2464c0bd11912c2e378866916152e165338a59064a295a542cab3150a0c9453b4afd95d630441988b8494b72be41938b1291130cc41918afc8c13182436b80d12905221e4438a65111224d44d08a6923aa296a994cbed03d946be06791aea6434dec1f793210b160c6a6f1d2d9278a0a6a65dc6091975360e03580b29977034414d48a992fe025c50f42619d12378c11e8e7084bf0a4445482b1028609846c1825e91530a4465d46778a5222a433b53238026063402b4317a13a0c5a98dc02700c93d4e2b38fc09d17009c0168dea93ff3d4c4ff8e8aa62f4dbc60f531582260b7a987c2b9261e0ac2989d2e9245e1452987c0eb05354c2e83e8bc08b730a542dc52f990564baa97ac399073e0ac2975c5c90c21464e2fb9192a5bb389c35c8e2aa2e7160c2cf40c5818a45ca95cc11305b94abe9b38ac098170dac1c28c0aa54b502c60c5295a8460ebc6168cac9493154c27c8a489867506c6114beb86c60de45ff4a17942e2fac1b98c32985f11a46178b8885674a546098385141d0ac6158806b056547266218c0d06fe286a678cbff18460d9c5194a05a39228146788c2aa52b0de41bb8a22a30346041fa4fcb988a36cc6074b7b96f652045cd4485890a3f2a8e4d1c914094a3e60e8bf906d231fa921c47b15c548e660b8c6906f22e721e4c3c9170e27841bf8ba887930f24611838514210f261bb83c8942f507450b5181a1ea22a27fdc1dd24712e3e2d9930881db1be40764b8d805a4602089c113171d16462ff859095c72b8c5c684911ff51bee37d86ef0d292e5e5cb8689170937f64ed844a97db37f44e84117822e044c5f682d8a30716dc2195073a6c6460c92145b78b6e41ca3a4c4910e914a2e5d68db317114a162db85bb2079246e48d9118a4e70e1c1bd8b90878b49241e25183a6c64c642479024961f49248c149c5938a2c3a937c43f251e4cf292bc7190da116762ce918291ff124c47f5251a0fa468491d52498aaa153c2cf4be389f613e45114a3fa16614a2509c37f17c528165028a3f06d2284a921d00509223ff263dca2f183e31ec9c88c82a47b1534a5d4c85990a30841bf8a30a47307540dc455f8e42157a47fc2ed11fd23261bd88c8863b052c18e48db85d6236a44bc1fb112d46e69eb8ae88fcf46e43f34bd7805a2f5a46fc49311bd24160158904a25300ec89442d38d520b4a835c27b20d522463868890a16f09ec85b503184f640c2694c39f1a5133de0a58cf69fdb190c7f6520588165312380c2230e010eb60f783aca3d7009c97c43fd8e1e0ff26cac5ab298d01e610780788b5f09bc6ca459d8b5e16728e6cb2b0d122c428ddcb57153e08945dd515d96da275c1b98b52a28b30846118649182d1b4e3698bbd065630a2878c33721211ea63d48abea1cb308c27e8a10a1571cb43e083d2a07340e4855832f15d62b0a855ca9f0662308281cca7915d62e1a800d3f7142d3fee24290f11ff5373e216842f1b071554684c013046d30be615838514252fa6322937d215523365f488cd185e2f3c6109387146130be197903897d331f45d1832f18392b26564945115412ee655f9355153d2e3e08b81ec95232a449ff42d385a60d6a3d4c7a915892e064d68ab506fe2a72577c7210d2927c650b832b13e1))) (q (q (ReplayFast.packedGroup 6 0x4012454cb0d1825225e8128ffd090e40721a7c34f1fcd22365f38c2b06c63002443c29b056d053e0a78ac68c834ba408d835b06b219049be485390a63bda2a9d3ff25d2154c279ca4f09e6291241bcb890d122eb23d4c18111a91cee20a81aa8dcb2ea44f0837316f91ac65aa8a9b044a2eda08bc11705b51a5665d8bc10dad19a66ad8d348bbb28f451d89f713b224a43c289b08bb72a7c55f8a6f156e21dc3c491588b9b08bc2e645d785963cb4378835a8bab3074a278a2c8b9b052c44b9122895b16ec85e42d1911a448a02ecf210b9901662a685550aae35ac6694017802e1c84316805900ba176c2ea902a80bb005c316901f00b318b425680170e4201642eb85dd2055016625682ab00ba1ac402c8a99002e12f41558ff080b3005c6d18aad0c5a017402c84ad055612fc25e86e5014a12dc9188e5705a205d435d82f116ee0c9c5c842d18e421a54334911f1e760b44965873b064e0cb45b946e595662dec91846b18c5a005c25684bd055601745568a9d079248c2256c01700ba01646bd821b043252642a7800d1b5e09949f040598c4201641cd805d0c5a005c3908da31e7609d43724375a8de456c78984871e09016631480170c5a407c31680170e4235ec25e84bf00ba2ab46d1806b095a118c81f83750c020e542238a9d03f605fc48993e7225a016478c44ad9af612dc6d18e5721fe52641308f3b14b5017600b862d00ba0aac25e889b0f524f4454e405d8c520172168c6fb087e12b202ec0170c5a017480f81390d5a12f43d48a9c80bb017400b862d0e421a5433586fb0d5a01ac45584bd097e12dc3d482e11b46183480f82ff039200540a383f522462e1444383711d220e544548bf082eb396441b900480bb36bc89980170c5a1c8434a866b0cd23cec356806b097a12dc80f82ff06be11ec16890b7118605d428e85bf2242023446582171116007c8c6805c82eb1ac428b8ae3164e289c6309349182e05d463445bd8b7a0d4c48481c88f532b2413f862d1592085403593d10556005c55687210c1a0a8472b9011096e12fc25e89d504ea098470392310d2a3cec3348b0b2796147450293ff1666447c4e08463155643dc21f87a91b292cce92182fe959318a45644afd801e006439b821c959318b403580170d5a4f6c85b8261155a395c6d18ac92461296e8998a5a915322a45f18c4f09fe287a52dc35d246211ec13893ad14b52b261389446956740fc9e88b80955b18a400b862d0d5a407c25e93aa86f701ac356827d216e4f6c87f4017802e0dec15593d1207218a4556837b055618b400b818f0c1a2b2436a8ab309d61444a0f4ac9802e0dec9e8862d155a0aac0c7860d15662a647d14ab384d209847d68fc1273e09d401585450cae3d42556c27d06f518e65e88639174d029605288c286f7005c1bd89fb827252621bdc37b225e005a4f8d16d15c526de73486d39d4e3a5c74d437b86f61ab400b82b125ea230c1fec131026e06bc066901886f7005c0db9123028e1ab403582b10c42329a00bc01707fa177c36a837b07f214ec9d8862d002e0dec1fe82ab0bbe09a41fc86b3206a01ac929943b0da51e2e15689b68da710dc74481931f8210fc7d68fb31ea641322fcc6d315910ff631480170d5a0ff48e386f113e10ff631690351d1201ac35683fd1f764ebc2fc43fd89d614ec3c5437b802e0ff435689fb06f6177c5e392bb21210dee31690350d5a27ec0359109181a2c6c748837b14350d961b2942b142127ee31480170e36116435683fd166647a44f8d091287525c60c594c905a21ac2454c8a928951e2e3c58b111b662caa3c5cc311b6640221fec3fd0d5a2a7c554868921290ff600b90350c5a18343c585df07f91e2e31690350d5a0984035910908b218a47e091cd186209c49aa90088bf301ac9fc42c589fe26d200bc629002d0ab64f88333064e27ea0cbc9710f15005e31682ad0556065c00b85f9155a114c1fc8a9f158a26bc162943a955b2ab42fcc197055a0aac13482750bf2081ca1d938528e917e63168e07041e48c4035860d287640e464282e11a165004199928f124249044718a11184617e45f24017802e2acc22c8aa89567005c556c2ad05562a7654f8abf158a26bc55c837f22c5005e0cb862d055a0aac9188a9d08b2081c5e38afd002e4522555ce3f047a3cd254ed43b20724e1464b8d0b0a3a2b8c50241978c5a0ab415581971b7614ec7dd8ac5135e13fc55c41978c5a2a747e08193206a3a241fc82ad055609a43068fad04ea00ac2b38f511f46065c84384b108a614ec41389c51f761d2c6aa8fb2953b18b415682ab206a18341fe8dbb096211645568ab3156a26b454e93eb15550ff61308fc11f5a09d49cb419783260f7c7d68f511f4600ac2b385ab210e2084413905f0e96442c94c92790692018c0cb8a1707fa4ffa162c37f27bd0ab616286ad040e0ab4a1d91490dda51d2162c2c50d5a4cf2162c6ad055a18b4a1d903922920b2c162923116dd4cf659889c716561b1c5884c319312025c516497192e230c41c38a1492e30df41bd8a4e91a707dc46948a992e2455445452d593824b5463f42ada06a18b403593f90d5a40d4316806b04c20ab425884591182442415f8192855b4d1c1564add95ba298252fd33d14bd4fe65308add1d114fde0358462a7cf4bd480c53e18562188414d53dfa642) (ReplayFast.packedGroup 6 0x49fc58041c787520a8c90383a905460d1419d81652202086410d906d25e2003c2a882db0daa071c25a911b15c62d944dec6372049071e36a80d5144e071c8398e1d1fca2c349ad89bc944f130436a8ea323f612845718b651476289a1d4c15d02ca0c7c03582b10e7634a4880821904364bc4005800f0a9a153c2a883a9096e12fc1fa911b14a64c245cb4a538daa2b8c3f38a53191a0e5499c8fe88753086c2a78219001a4bc40ae82b11a52080c07592f500d60ea45c285191cee099440d818b06ae1ba49544b8584360574158820307520d1c2a892f10e7603ac97a8165063e2e14185934109d6453418c8bbe970b0a6c8e893c918124ae21d4c34725e244040ae82b11a521cec07592f502ca0c7c03580d50daa1f9c5fa8b8507520a5445884c1080222125c2c06b0daa2fd41a3815d1a5203ac0b2820305320c445f68ae31e810ea636a87e723a22fa45718c2914a62e146468c2d1a623aa41d493169cef02241a890c52571393e65d84609c3b393c73b8ef69ae303544424bbf977e3be47be8ba985da3faa5cbc06b05621b5c9684afd84f62bf2161c2c3200a159480149dd9c3a3e647d3856913b92cfe5cb89eb0d121f663ec8a0e90f315942e8908120ed1f9e3f3887895432ea48638ba293bb4c6c0138d7090f3277443c49cf840601ac55082b0939b48047f49317233e2cfa4dfcfc11d1209c48e648cd919a26ee4ff8a0a8493092453049a1820617020e3c9bb134227344e781c7137d3d7e06a83c911093cd68c8829b19764fd2262ca7309893c4e36b84609c9f393c77b802b220e483478941a38ad2068a790c395237922161ca88849e274a6404e81991d8d39de73b8eb111b639fa77bcf6d1d5e3c6c8148f9300524b9263dcc7b1f7a3bdc0cb868921ca508498b8b109def3fa42e492009d9309c47644ef39d5e40848018ef32051042677c8fcf1fd63df47f081090b813b26764910700561f2c3a692cf013a06647874ec99e0a3fe483890049d533fa478d82f520513a9e74e83951e0605d40cc82f513c13a8e74b84c523aa3a44137938f1eb6076c7a348859fd23f3c71a88851fa9026e80981750aca404c74e809b1ec911fe08c847e937b36ec51d89bc88ff022c26d847e965303b489244e189ca443c13286ab09c11d262b28748878f07c41e34b2596522cbc58d8b2d28e22c92619c17d206e42cc8c14beb97d630ca384c7090a712ffe1b7838717fd3a5e90d8f6d04d63aba727ce4f1f9d39a60158dd29c9f40147c28f6111b6400a723c8d506c1126605981b509312e165768baf17120df45c249dda4e62772584cc1716123072719c6492821229e4538ea29c4b11642f44b3b867e0ae2589c2251799272658989c9166e53a459d484b94ba29644d08a691096299a52ac09714a919de31e86769c2b04e428e4dc184fe17a26aac6291aa932365899355166d282e18c9200877b0eec1de8fee80db308c60c8c1517ca30845ab869b00d923a628f85230a4a3232162ca0b058a2b52279c8e909e5302e1ac825b1b812efe5c3935717452ab60b28aad038123565d18b9d09f22ea244bc8d5112d1fce94387f291d323a46054405880a49ba46dc26d11b52a8e38990b8912314bc448473b8c5a1cea52dc281255508a6176822891ef148c47b41ad806a06b2524cbbf154528de52d8c1689e728dc52484f28fd348840b746078be217cc2a544f789ee293452a84ef148d0b3e167909d0636181c3f44e05a84a4f326f1cd5d033e06747304dbb95e626f427e8af089ef13dc27e84f11955357676f8fa103363a1254cc10f1531356e8198fae95334d6454c82d69aab4bc413f8c9b8bd2462415c431986ca50b2047c08f063116f62de8528985330a43448c9a9a9f09fc15c4ce988021b5a399c71d0a161cca574c09715d1179e2f38de30016522a1fec39f07f9334e5d48b8706d22df2659c4170149329e0fb93b2992f38b470f84871c490b961728f72990b00ec48b4c2b9a620eba609c11305ad302e9f78c7e90ff21fc5d3458997821b5c2c44c01801e4af42ab92c097eb14fc3954abd894a128c9944a95958a2af455d8a87152a0af453c4bf1a5d210ca453c39b05ad1fce95188a6893f3f4c7ec83fb1c7102863318145093e1fcc0504be7a7a6007a5e8c6e11a9d2c360cd819f1df1282e764814e86db302c52a836d141513de27b8cb096172c2c5864bc3801a087a33fc70f0cfd2ede50d8c3709ea30ea4fecbb717860d9c4fe4bad8d12305a5c8c0c725a12e165c4935517592dde617850d16e719045714b7199d2119a5aac1df03ae06e2509c30d061e0d5444181ec915349544549403144522a61c2836b17e918ee31d88a916aa284a5b7c399073614325aac34906e618ea43fd3ed200121866288385144114362868d5d10fe21822c4d36904661624029844a8a1b21fc2868d5c961b28cc1b68a0291670d640ee88b296170e141b58bfe912322443848713196522f606588bc95932e1c508836b17c928061b18a009037206c1a34a7796e21e1453b4915a6122452559c4bd08d52ab628e92cd155705949644a9b8ad645ca0d9c1b3035e07b254cc643245d296e60e84ed18350d560f68355257128ee7f28f1713ef066475449d999760ada4eac19d033e39aa4d8ce4f1c2a38cc70291051c8d235681188d492133e0c7af8ff7220a3fca46acff90906)) (q (ReplayFast.packedGroup 6 0xac414a916d21f22b8c0c3cc3718a6319462f947118cd0536064814d00d606220a6c0c900d605346bd8519096e4bd407581c71e76061c986949920323f7c2a78551011210e413289710a2e27342b88a9d074a26fa0c3c14d038e3cec6bd90f9096e01ac7ef851d139a1f9c0cb82ff138211ec51d8ae32739053697a80c901d6071c0358187052205340ab901901122a4c06184010982054c230414d8192061c14a82a321f24bd40e3820300d651d40b79133285e051c0a684510b9e09245fa89a10a3a27c2124c6d50a2a1a8c27493a908f6154417f821a830f43e497a80c901d6071c10182b1240e286412f9189049200ec0c34249840605bc17f814d08f61c8c28e8ae2831315cc13c418782ae042c80c8dc31469059e25b84bf115645aa064c06b019212ec25e85a302cd0616045843082cf032429d81c7040601ac0b385e9247a4d9c978945328ea45844834167897a12ec22a81c7096201ac06a90f9057e1b540c290ef02ce22120c2d1fb1649032697a80eb038e080c1318157203203241fc840d08a2105425f84b5030a4b3401d821d0dda52642a685630a9e1544170911f0312061c15190bb0dd246d411a88970e45061e06a9201032e061c4e08a93086201044d887c312110626966806b0bd2080c0c482a32176539c37491b5046a273c1244189912e1ce20c2d36704061bb4a4c83b725764534892943b1375032697a80eb04c64064035818506e2168c0f19249096e46440648d7b056244fc2e98189098a1b5c26fc4df0865032603585a3096e464497a80eb2032080c0858157038e1d7c158913f0ba61a8c352818d01923c4a1b8c26326ce061497a80eb04c640640b8811d038e01ac3b3803d259a00ec10e86ed0a9a15441b884b71e7635ec88f835b139a282e44b8a0486e3130498584c120fa08d4151837123f62f1c4ff4767a5ea03ac1319019038e080c26286ed076e1b5495d82b1209246d434a418580d606142d184c5197635ec15844c580d611820c2c1c70ece4bd40758263203201ac23092cd19760ac401d86ed29321314a7384c102a606142b885e50491273e4ff8e972461270e7e184871f6d0dc657b83711f823f0c35d91c4898b4ee426248cda6f6368c260476784c6241ca4c460b865a0c8c57a4263a5ea071c101947502de44cc0a3814d04c6103420a84bf119a48848a085570546446c305851d15c62682305c2030aae01ac91e8767226651d430548cd840605bc0a688cd120e147459987238a3a2d9439149a18bf2348a483c06b231250cc98748cd840605bc0a692f501d6233428e890715c6428c2a8821a920f14745b28c990c6e0e947e148cd81d6233414d86eb0de6469c36748cda8c20ac244fd0a3279e45b2391cab90bcb3eec1d2ce53047a3cfa131c263038e080ca17816f029251d403583a5154a15fc26243a5840650bc0b78147226651d479d85e52442155c1d282fe8bcb01ac101942f115613166bd930e84c7071c0358263161e080ca17816f00d622ac26287230e324c3c2f29220898b080ca178f3b115605bc0a492f501d6246c14d89ce84c7080ca1780eb00d635ec0b7814d0292051c899947505623cd444f8fdf06be1f9c16b82e504c627fc83690f9201648c4262903e913f1bcc79d8aa5261d212e26f91828ecf080c8a8947522660bfc0a3911305bd1ce644f8f408c17444c46643a98752287a207cb8f081d13164258394830f080c0f6818706310ea68cf8a0e86e33e8c9e08b15233e2c5c3b389c286af147427242638fce2bc46dd915515c9071e0e384bd09624bd40ae820301d614fc0b58371011216e41d4833b054628d41318357147d0ea697a80eb02d60dc404481c70a7614fc03583a90b6a17a41ab86d0875305940e384bb0a7601ac0d584bd0962115403580d50daa43e415f8b25110a41cc44f4371838e14fc22a806b06e20cfc19d82a30962059425d81ab25ea440410c821b120e0afc007860b22da3a9c39c4371a5ea071c29d853f00d6080c1b885e9247a469c19b9433261e1ccc36882390d4a4d8a1b8d2f5038e11540b284bb096212f403581ab01d614ec0b5837105623cd403586d521f20be459291fb141a13121b8c53b0daa03ac1588f3500d606ac8808f5e838f0dc40e3806b0ae64b620e3c1c7067e05741588d290e76059418f83a921f2268428a89c989a20dd24d0c4eb2361179e7798ec91d623a9474c89a11cd504266b884a102110d46044811306a241fa1d4c1c70e760ea221cd10f03164b4a1d4c33f063e01ac36a8c7a86e3071c19f80eb05620cdc035837128a615cc2f34371838e0be41d4833f02ca0dc421c934086e3071c17c90f9075213ac0ae833f056234a40b2831f06e20fe428a84d1236226dc513826b04e219b21b8c1c705f243e41d484eb02ba0cfc1588d290e760cdc1a182e102ca0c7c4e48a0b0a2e4ba42688371144f26dc8ea913909264e3a505c06b286645349878bc123f62c0c6b849c989823f2c8fd84a11d2e04221d4c1c7067e0cdc03583a928a615cc0058e05261e48f411c484b9eca09ac74e43a982ba071c19f82b11a521cec19b834302ca0c7c87c82f90daa212c1d49073139230a2425c6d510961004790837116e6227a425c6d500d6393c5e091fb141a35c221cd14d14150ea64258438838f071c1d483b325ea0594075816b04324bc4006800f2682) (ReplayFast.packedGroup 6 0xaa4964818112ee01bc0e084eb063e07661ba91b0829b1b7c33e410ba33a0a6a061c71d0d9d026e8fe924507ed02263ec8377140101be037809b097e12ec1ce8399287608ec1cd839d073e0e6416b91bb0d122c4c5b3406f8136103407b8089013601bc101829f08a2100420a81d9055212d425f84bb04d201ac06a80c306b603ac13f82750786042c36a872b113e0edc44b814c876f1b5444b8d2286b7030c044809b00de080c14f8401082a076415484bf097609a406a84eb0a2a03ac13f827506b608541e1901905f613542688b2928760edc8d843c3a8ea44cc8a0943b09ad0d6e642947522f62a3426b40c38136022415484bb018609fc36a8a9c8187022404d806f04060a7c228840103b20aa425d8515078609d41ad815710c6223c06182230bb50d6e04d806f03b212ec04482a906b50f0e044809b00de080c0ec82a9097603ac13a8c8506b744cc1e341d9813610340ec42d7a8ae2ee20ecc06b011209fc0b2831f013612d425f84bb0406114414f82a901d605ac0ec86d517ea098c5718d2283b303ac0b5809b01ee100420a80890552026c25d851509a2062c16b827f02ca09a406a827505f21214044827f03b10b5e044827f02ca0c7c04d84bb098a076604d806f1ae1061e8a39096829b319c1998c16813701ac044829f030e12f404d8b5b186e30fc50d8c3d0bee13ec21d409b830e03ac07c82d70406026c1ce94750ece459a04dc8410406022416b80f9053e0aa4075818700d612f4230803f04fe09d404d87e70076055c25b86790daa05340f192490afe1a1c3469117220615bc88f856105c204cc17d85831166212c1e181ed19f2309c8ae414d897a12dc37d8f3b0ece4064085835b029a4644119858926460e5426d889726dd05362f28723161227040a6855316ce0c9c1128f288137022413f8187097a1f9c044829f05ae03e40ec8203226645048a7827504fe210415480eb030e01ac25e803f096e03dc06a809b03c6428c36a8ae316c6305c6318b650ebe46c204dc2610bca15c42718f0320260e5401486bf0135138e25491ab0aae428c271484181120a7c154818700d612f4420484b8896137e04584df110521067f88abf158229bc54e9457202a464c35285c31fbd1f9e28a851d0d463f7a1e3cff1153a444ca2b4187830e01ac04482a9053e2aa46208b5b181a30fc50d85f706660f1a0c3c2d7040603e40c3947501d60e743f3845509821d9c83e47e785ae080c07c818728ea416c075839d021601ac2d1808905520a7c23092d1264212c429f889f04fe09d401d8395122e1b542eb8a0a830f01ac04482a9053e061c5e387e708aa468a3f3cbc708c212c456f8c41187e286c38881f11855061e044827504fe00fc03585a301ee0aa407c82d7030e1f9c03585a31782098403585a301aa50ec7d18fc11f5a3d447e185670d76479a0c3c06b05ae03e404482a9007e212c0c384551081061e2d1846125a212c43f385a307de155c88f8897030d212e044803f00d6168c07582a901f20b5c1019133285e076422a8dbf0fcd2106a1d9378832f065c53747e7a876064a3b3c03b05f6245a1e1c49f06e20f0c255823d060638c44208e2e8ebf21dc193881317aa20ac5514739a4620622391ca05236d16e6934832d06462ef226bc1931f5a09847458f5307a21f2c3a69299013a3afc0cc8f4e876f270c7d642d785ae0d141a186910d161a4c25e816502da0c7c044820300d603ac13f803f08c209d426b816b076e146437986cf259a2ddc1ca91a28a331a44345844b207a022c42543b7888a0eda26bc6f70d9e2dbc6b443b783c2220c5f683b70daa2b8c6178f40876f135c28a430b87e245e41f742d785ae12c40b2806b08aa14ec01f83b685af022413f808904fa022415482d700d6168c0b280eb02d61bbc1cd86f70d9e4d046db89c11612301c6b442d7807e01ac0b282d708aa12c429d83b685af022413f8275055200fc03585a302ca0c7c13484c108c20b5c17c8be9068e0c2c91d844511621b9c5fa86b30daa4c4c28c84c593d60dd45d642d782da022413f827d098209d4154803f02ca0c7c13482d705c204242dc84c50c822a422dcc16d02ca022413f803f04fa130403582d705c2042413a85a304d2035436a85151392387216bc16d011209fc13e84c104ea0aa414f803f02ca0b5a28cc5a31eb23be47e78feb1fd213a62d58878898b01ac2d180d5090b0dd470e43e99f263c6c81481db2005042603585a302110b5e03585a3063e03541a391fd26d248ec6b886410a1a2cfc35982d684c707840ef8262876f168c839818686e33de470783fb1ef50b668038e5b07f6405a16bcf031d3a00a404d408981f2022215fd3a1268a2bca13cc2d705b208860078220811303dc0444263822a227a124c48f0909071e4ee81899f3e3e9c2438f98829b2f745e984ff13f103261a38bc1120d0226035814d082a022425e85a28113053420a80c901d601ac0c481c70d0e1a346bd92f50562492480c8295011237cc29441c780d6168a0c4c14d082a03240e3820300d651d40ec942f0d0e1a342bf906d0b7a0bfa0a6c0c9029a115429d853f097a12ec25880eb0312416c035818704064bd40859019112e02242dc916c831305340e390ef0311065e55b8a8707d22aea0c4c1c7040605bc0a381d90192053422a853b0a7e12f425d84b100d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e7ca86c90ade016c7c5868d1d061a4470d80230b3a3e5c1e78f770ace0fec41e87cb0f8a1d0c1ff8edd261a3e04134869487ff0fec84d823d1c263c9a02dc691079e016c35090f907fe005c7ca86d18ade45ca350c6a11f291b2601f8f868d4308541ff84078b061dea1ffc4071f29016e3488e1b0d1a3a0c2ce8f97079e016c5e0858f20fa0fdc21b919107f232a41ff8f8d1f0e536ca6a469f87f20fec2cf85831f151a562ed82751e991a461e7816305fd1a3607b827d01660f3c09c82fe8d0f45c400b459d84fe0f3c9b382fe879f0f3c7ca8d510d0e01ac13f859c8d0f0f3c0a992f1079f05b470d83cf0d1a3e548808f8707f61a1a346c68d21aa3e52346cf810d1a0f3c47d468d9dba0f3c7cb8e8304e206643468f870ace07f403a8f4d04ea1a3e8368f948d1b44041e7c3cf22e23e1a2f2c27521f10f3e17e8edd1f02179474181991f2e09c4170816d1c360f3c1fd8f950d0f18647c543cf8ace3b740fe800700ee01d41e788f31f1a3d347c78f910cd3133496946198ade179e2c1840725c117968588f948bb701d43be874710464b0c04f83731b610de61bc838506fe29d21bcc9a506f226aa2dcc6e90e4e206a2cbd27706961dfc3d6838a8b2b0f4441e8e688ae300b40158e6e8ad73b349f98eec8aa72dc42354511802e0ada16fc22f05bd138e13b888689b701b423544d787d211aa262c5b91511129620b804c87d30fa428886d4890b23742cb801688c3148c2908c6a87d318a428883e9038203dc8f8845b87d214440e0828107d2150428881bd03be11340e0845508a6116c91e942511ce112c25883f488b70fa42a085110b6640dc0de4439815207b2209d12b0d3e1b32207c80507a90fb645e901887d3144436a827f0a224d9c36a43d792922b9c0318a56878f01b415a43c583ee40ea085c1df02fe042a1e1ca13022d0ede2a8854d23810d6e07c831d8062519a186cf9d1f3e3e844198f9885af01b455942d1899e2742162d3f708c10a9e03682b8854734c43fa429f8c6a04043a042918bda204c92742638d2e1b4212fc25f0e262b5a12fcad10e1a2b4a11bd177046d03ee56d80fb14ad080e2ca8fde83fb00ac6d391d8829f0b140a741e18ea203720ecc68f0c56168a0e3c53b27ee4b420d9c62d122106b663c866882f70bb499d41678522097c903407180da054a00ac00f002a01c20a9c62904fe2cea084d2af14c1041e2a7843081cb1b8c9b840c98dbe4f0a063c30d1cee07b205fc53b15c502a625290a2814f0a9c58c40a396161b92037c53b23f101b603780a3026e04e487e806f014604e4036839d0732104c9318a8d1ab1028e03681e1073e0e6403792c901520ac2036c06f04060324053806d027202fa036c06d00de032405180a701ca224a036c06d018e01ac0d540c981f20322075c5a3249215ac30c83c511321b22064c06b00da031c2d1806f0d26230c09c9102818f105403640c1a2aa2e1a036c0f900d902fe09880c080db03dc03680bf007a02fc0ab816500de04dc09c806d040601ac07584b108c2031c9888acb02fa0b441f681531aea03242c440eb80de01b405f81570212059409c820300d603ac80c8acb030225dc0839191035a13044668f3b196a059c92b817b0bd106b622a830a82f71304466827f02cf3cec92b816702f62fac8eb923882f748c47f841679f7a3f0454a93810e723d02083c06f017e04e40839498821301ac5c881b2820f02fc0ab816500de04dc09c806d040601ac07582a9203206cc76780c9020e12f413f86d5207218dc7e1410782ce1302064d2ef206d02fe05f806d00de01ac06488c303824b246bd82b102fe06040be86910d160cf425e8aad25a2460ca228695207a1a848ce40c9840601bc5aa80bf096e4b240c0897711860704275831f055212f40d640bf80da01bc10180bf226650bc29d81fc817f01b405f806f19ee45c4964817d038214ec5aa833f040645f40358aad2866041c08485b50192103a084c0bf05f201bc05f833f020e0ac40e0853b155a1acc036806b25a20c7c2608b55259233dc170820301aa04240bd8439172e12841ba85e682f714ec275869513b60762083d17100de2d54036827f04d202fc0e0853b155a50cc03592d109820b8410180d505f209d41098109020e38741f68dfd06e902fe03781c10a762ab405f833b07664bc403792c902fe080c035806d038214ec2608b5527922af48b88375173a2fdc6338c651796234463140bf80de070429d806d09824b24275831f068e02fc0bd8b97094206b68b881d882f70d1c03781c10a762ab418f829f04fe01bc96481c10a76130405f867500d64b440bf84eb040648dc5aa93c908964da4250831d0aa20f5c0ec40bf830205ec81b902d0ab602fa036c4bf00d9030645b80c080db01bc10181ad027201b445b82a280db103422881ad01d601bc09b813908b6080c13184b507f210040ab8acb03da06cc7678223293201bc09b889d00820604979813901aa0a7c15492f70daa40e47de8e4700da0de40e341ad84c601bc10188b902dd030606081ac854703a40d6426382ca03dc03784b508a20fe4101806b22e203ac16b835b067e0cec5c182a307664bc49038c132592098c2008375164e0fa490d8f2086b703ac8b8806f096a116c18f820303824b24275818112ee076216bc0eb22e201bc25a845b0406) (ReplayFast.packedGroup 6 0x1b465344efa30a4a5226cc4d922d901762b3805c86ab190c1aa44c98d3213bc26447ad80da24d23bfc27f1c491df65f58cd28ef729949ae8a668ecf1c343838c5086f30de45538a7f06ee26e23afcde31aba3a1c0cc8ee68e8f310c2778c3a8e730a744e34723a5aa2d92385cb6318ca31a4593906f17ed16c62d887150e16320a2d8cc1f0e0e308a08ad281099a156c854847d264a0452295c401087e071a1a0c03701ee09f407940678ece019c0b38ebc80cf1c8c6fd8f1d0ade0d042d88066868345c478387231bf63c742b7875f0e720fec3a34067a2e23c1c2958f1f0e4637ec78e80450ace019c06a87670ebe1ce413a90b103660ae48368e6f0682297a3b3c75f0e4637ec8b88f070a563c7c2b387391d963c742b790b10b3e39bc2c1826f1e1a0fec3958efc8ebf105478e42c18ace0b020b3c27502cd17a602382c08b631ce420a88fd0e763af411e8eec8a5715cc13f87391a4248f49e285b10a563c7222dc5e908ca11ac22d910889af296c26b85e88e8f45cc7864741810600bc3f9888b1e711ce63168f1c8e5715c434647239e3a1c7620c862d0dff0b5c91a46fb81ee1af620b94a68d0700dc84c4055a32232ec02a8f34879f43bc23541eb83d609f434183ce8d3b084494f4683827223ea0a8c151062917ee2fd8d5b1f7d17ee2fd8fb5090e3eaa2fdd03309063ea2271c7db29a90dee2fd835883d7059497a86ff073201b40f5823b0446138c0b1837a8cd701b415b463fa7c20ae2309c6bd1f4e3e8435c8fa48bf70e6c0e981df02fe32122f5c02b209d17660ce85d5891e118e016812d21f60f521e1c4c302350e4e036846486cf4c1c8ce81b8857b31a46308bf717960af462f436580da530a060c0c117450d8e13482a6829305fc54c8358815712f403684bf015604c40bf839b203204dc45e8462815712f425f817f073601b423582c501560e4c0b540ab873605fc25f84bd058a052424d80cb01564214964414982fe12fc25e806d08d6052400b91c3259105268918149097a12fc162806d08d618040fd947504721c843358f19243102ae0fd817f03720e6c25f806d227602ac445804d22450c662b48658862718fc1e1411382260c4c78a801e861f08e42ab9314848318b4101c56f11f9072e374830f114d037e23784ed03963cca061c36302a6080c1b380c3066e2ecca2b85d900da25cc1b28bfd0bd633c44408c1d10ae17549b740c38bb2054c101836700da25cc0f7836517fa17ac67886d509d617ec5fd870d28ae030c06f8b570bee47b497e869d1819030e0a9820306ce17ec0368bfb0bb217ac67886d509d6030c4b940df82a6080c1b385fb00da2fec2ec85eb19e21b54275897301be030e60a9303183a1c7406140df82a6080c1b3945700da25cc1b183650bd633c42ec92bb0bf60c6413e861317fa07bc9e48bfb04ea1a0c8a186d509d6090437d8063181a054c101836706ca2ff422680de8df738a46f0943b05f64492120c22300da25cc02f94a722ae090460a8775102a461c34ec44d18391a0e036897319764ed460a805f22ad184e1b18215063117ee2f58cf10bb21c6c37d45d5983613d43df84b11831080e2f58cf104062ff42ea87190daa22bc25e85148bab17545fd806d12de080c5fe8be50e2a170c3088835102a12f4341420397ca080c5f2806d12de17541518bfa8bbf1c4419993648bab2f942f58cf106c60c642ef85fb17fa1c44036896f02a607c4150945716a60ccc1d780bb0f7619943a9806323a62fbc0cf84590ba917ee1a1812f113517860ce8db28bb309fc18c415382a60dae036892682a728443918bfb02a62ff41b58a2d0bf617ac67885d910ae28ac501869d072212c447b8a288bb328443918bfb02a62ff42fd81f50b86184c101c33328ad054e18c827f1422035439181530bd633c436a8203252d054e2f58cf106c60c640a986d50e5640420a9c7190bc217640a9902a8e4728442f58cf10632177c3918a311fbe1b540978f3b0e5713ac29d831f0bab36cc2ea4723863228440fa87110542275ca2b80bb066619941d780630f76286c40a84590d0749042ea45fb8dc61c54a2b83330d06355c3fa436b97fa4e54a2b436395920dac501836313c10dae1b3837716f90d962f58cf1063212f42ea836504fe3f7a1b2c5eb19e21a8c60d84b7183228440f98be526024dba06fca1117ca175418c836501be515a0aac0bb0521037e03589730e1e0dac5c381f305422d5c05d8291181a113c60a85fb01be067c8c5880d102643042f6885501c2088c8dd823d02aa4a92148c70f00c633f206fc0bb0522037a1b2c06d0e462fec2ea88e111c617ac678831906ca25cc13f86d509d64bf45d885f10be61594846864726dd1c8e5fd806d12e652542ea471d8bd633c437386fb80de1b52372c06d12e517ae2f593fd142117ae1bf8d168b6316c42f5425d8032003412e8cc48dbf01b40af815726ed1b2613e82f921fd1a862498c6e8d3f168c8a580168d2b0bcc2e046918b06044493684a108f2154435394cd088a14aa347c62d05ae168a027c04f24590f3e0af806d2425016e1e7805b0d1d0f3e1e7827d1d051a361e885db0f890f3e02d83cf1c3646547ca459d806241ea1ffc0fd02790f3e13a8f4d004609a47c0827f1f2e0f3c7c385670bb61f141e88f950ade18b434f43cfa202016e02d84151f29)) (q (ReplayFast.packedGroup 6 0x1bcc16844af8d761594459816d00060b8471f849111b6380c8658886859304b41fc8003116604040b682f905fa0b842ae88ef25120fe472285670592063c1c58e0b24ea1f043e2905f104641e445b435991da0d64582438b806e09ec86c42c99c8a159c01b8ccf07f204041708b8d091e395493a87c10f1a0b24318838b04d209b44768e0b0b26039c14981d501510e2e1fc92750f961ebc1708575071653243598477095e144a2bac27d160915766f3819904e245c4722872b1c16159c2ea81fd1caa01dc3348e4c825b0fe400188b3020205b417c82fd05c2157446b88d10aea379c0148199025a1d643e3910722e239122bac16d000622cc08082e111de0b243ca87cb11e6382c8648575266a3912479c10105921e4c3ad826d0b5634ac09548ef916605b41a4834b013e382a468c2fd02da235c459800305c2159435d88b911a1235e8b88dee91a31aec2b2816d05f215741fc88b300060b8446d8659107220fc3c687c902f61a841a488d711a2376a46bc16d013e4a2470148d18bca375245cc02903320a7a45bc8331c99100e2b7858308061682459c73b05f201c47c9917105f2016c45986bb00060b847c2849300da22dc73f82710b6522de7c2805b0d7642dc7a4826d09d122ce17c8f7c8f571eac0bd48b184e216a403b90dd23ca34fa44fc03f1f9d15162498544913309ec1a493070a9e4322449d25d138e09d47b5488f8eba0492445c1010b811d26248887905c21ae414f8a231ef239f470882710e92018c4dc488791be0a7c0128e40910b22140ce819b1d2122164fb8fe490f300a4012802d1bb521de4db8199244e44e2395c5670e55218e15b88250535212e0ff81b8904f15942b48fd0904b09d415c474b83e2349239bc19d03323ab232ac6bb0aca23ba2d9c77b0a9221e22cac1990052040431a834b21b604b22a2c569020218d495941a38346099a1c4c57304fe08d62d992d681cf23b4073849883b30a1411a4003800601c417e873b1e3505660368d54813f432413d904280070bf403382e10b86159400181590d76212c04f85950e6e0f2c3a5802b11b20e242a28827104a1f2440e83d10caa0fe433c88630ade16849d3858302da37d40ec853b26122aac8fc486385fa019c2b287370e9600ac0ac86bb00060e242a288270f920f4417085950ef6027c1e5816d10ee3c0a1c4c38910c61cdc17e806705c2056435d85950e961dec04f88778a564c621c4c8630e6e0bf403381590d761d2c01583cb013e000c2b2816d1e06420c1e885ab0f961ebc763860d0d760b840368275221e0e2415c48638c1a0bf4033873705c2056435d85950e9600ac2b2886307a21f1c40e86550cf22442431c3f929351dee2b2865922ea441a3a5c2fd05f2212c72f806702b2000c170874b04aa39723a5c2f90cbe027a39bd17105fa1cec782465fa5a6532413a910e8b2b0bf403382f90c6a16548b88ed08b2b152400182fd00ce15940ac86bb05f2212c31a8e5f0ba2209c3e486331dae18c404f802b10e20f4476c85952539027e42582fd00ce056435d80030aca0be48b8809f0a9218c431a86330ba2397c76a8ed11dae2084413807700561f343e4842507a2130c23b8595894205b476983fb1bd1027e17e884b22e2019c0ac86bb00061594170809f0cb220fc41d87c9104617442d48e67220e3bfa04fc2fd013e1cec787409f85fa212c39b816d05fa170c42591710006019c0ac86bb05f20b8418f859504aa027c36a886304ea2cc22cac73b1db5027e17085650d7616a42e88825103a195433c88270f921d2c1df821104aa42342bb865f10ee09d44428df700ee008c967809f1e0a165429d80630ef522162b7925e90ef1aec2b28ec30b2a21dc1fc91f6909742c4425834105fa019c0ac86bb0006159417c8877006e0be413d90c911da2cc42a7911d260d095635d85650b5636c4410905f0f1a095243bcedb1e1e3b1c1a58d7c84ab18d412a48639d8a1234761484b85fa056400185c30daa019c35d827d166120ce01b8d3a8ec745c477744218ec64cb20acc2fd02b1000e17e800302b31cec77c400384d20bf413890f9000639948678f04800709a413882fd00ce0be4001863502b1000e13482fd04e20be400181599cbe433c76d400385fa019c1708159004e2364419816704d243e435d856505f2212c86790ad1d763c5c2a78551260e5324001857d1e16235c2108374800709a498383490102019c2b2800306ea4a0443185a91e1d212e17e82710e6f1cec735415984e220cc13482fd02b24cbc8678dd282b34bd417e8df71cd60564857884b0e6d000e1dd82690aca196441c883f24961f24001884290c70eec6a58d52909740c414980ef20d605fc265483385fa210413490cf106521062e191d504da09c472e48339df209b4763481b9c5e09b470147879bf2386472d8bd71c8502d601b80b486130c243c34805a1821e7484547e3872a05d417a8f028a8707cca1a414d8db2053202ec0750ace0eec2d581950322008c841805d107a47ac38387c101ae417c99685f70c2a20d40e880ff0086150a3b7c1010c6a1f8a115c76f04551e3e17a81010c6a1e3a3f3c437038d1f66310846a8f7f06d40548f388d3b0f0434e42d7897e0b5a1aac5672111072e37b835481c71be40e5405380a6038a205c18316f10d6e205835a877b0efc1de464383f2) (ReplayFast.packedGroup 6 0x3bec116816710820abe8588ef8845b09a475a8ef900e608b411e8ede845b3ad4116826900be0f2c0398017082a2ac2116c04504d2056477d856700da183441e87c10eda0abc76f823d1df215bc15a8285045a1054a5842af84d201cc77c429f891a019a11dc53b0c5a1054235422b8e763b7a113c3f907f63be43688ef083b730c459541b583b63dc41358eb2829b053436141a3a6922c9a0cec00321fd03160ce803f0189067620680c482f7198c33f410584564cb2062c0c504fe4bd2062d2f5018a089c37786f70d9e08ec1cd839d073e09f413a8ce519be33fc6818cdb0d760d2c35840c584ea03140828dc504d235046d28dcb1ad2437435d882109d2417c68c92771a663532096c06d10c503161cf839900da499a04fc715055d01ce001906c80e3000c88040498e76400a001c73b013e0b8400188b3018a009402481b500e201cc35d85650922067414f409f834606d2039c073009206d4038812d006e22cc00181051ffa027c0bd878d1072093c7fc827d215e039c2a881d503ca02a204fc073025a012445983490696027c7b04073a51204b2038c12d251204b401b81b5116601c400182c305920b4403982f902f61e4c3ad8817031e4a3217cc12d1166012403883490696027c7b642d1836a000c2498049018a00944598101042201c417082d105f2011417e878d184a05ec180834b11323d9c5e08f2285fb124c012924c85f30eec08082110e5a1cd43ab88390f221512168c3bb008e0fec85542c980e2400a096c8b3036a0124001807105c245c416182c920063abc0cc810102590b2602481b50d7601c48b882c31166000c17e82e10592066413888b90b2e22c446f915b20e63d843348ff48593222c74c427b80da20920dac73b00e206d481441db84da09c473c41b580da012400180c5004a22cc03882fd03b606d401b827d016202cc03f8ef483b701b40ed803704fa4bd40ae849883b714ec39d8eb10e76012400180c5004a22cc0cc827124ba076c13a8f6e83b70c7c5958689067e2c420dac6d50e6e07040da86bf146506d67568271112501be2b784068093012439d8fea80930b8400188b322e2222c7e7856f0bce0b8400188b3018a06d48b88071104e076c4458fc700de3f3c2b78635004a040417c86930cbe3d5c2d58075009214b4795406f85c2000c45980c522e201c441381db11163f3c2b7806f0c6a009408082111f920efc2d4888f0ed215dca26406f84f645c41708003116603140da8071104e076c445819b1f9a063c0828091004a0be417e876f10ee01bc29d86e70dd6147428a91c700da532426684671f92154c21b904d03ae07940688269146a4e4213dc6b322e20b8400188b3036a222c0cd92c71f99076e8b888b300e2000c170888b1fa106d603881b51d264a2403881b51fd201c40da8fd1018a22cc00181db07f618647eb41b584f610440da818f116618d400180c5004a040403882fd05c20c6434984030f1a30941808411004a040410882d1059201ac48843198eae20e4095886910a601bc349862b12210b46746890f1d1d0b2601b80af250e01cc0418aa5077a1374396427ba2e222cc00182e111163f3a0dac1b504f610448588e8c84f745c47e781b58aca22cc001810105c204b62498462818b05b4096803f018a38bc71c81a380060b8444588b2818b05b417e8003116604b40d180c504f60b8401f8e450202382c17c81b5069609b42b3802d24ba118c6f38def0c8215d20dac27b05c206646f38e0b0696040401f81b504da00dc13e835884f700fc17085650d7609ec01684930edd09ee35d86350202380c40d834b0f1e4b7c3d58e3b1bb6063c41940c5834604b401f8003116604040b6807105f20bf417080c50daa06d42b286bb04f6237c2578e3f03821d2213dc18f071637620dace451caa159c2ec40c5834604b401f8003116604040b682fd05c206d47228567018a379c0cc84631bde19a4726827100ee34fc3a287cd0fce108a062c16d199e068c096803f05f2027c864827b216e0e2c865854d0a9e01ac91580c514e63ce42548174836b068c096803f116605b400182fd05c218d42b286bb036a20e432c84931bde041433482c905a2027c864827b216e4d342a780c50f7d0b2671d88b11bb506d60d1812d007e22cc0b6800305c21e343f5817b0692027c0da8ddb20e2157471e41b58d7618d424983190ef6237c41d836f10464cc46ee92d30cd2130c23a8dde834704b401f88b302da01c40018e5b1c6e390c0da8e090346205c3ac8b58836b01c40b68e5b000604b401f8e43092622cc31a8e3705c20d2c2ca817b1bca1e4c3c680370eb620e440b8319031e0e1c3c78d3b1c9504b6459816d00e2000c1fc812d1cb638dc0da8e09069605ec3c987c90d4245c472141b580e205b40968e3707f2000c17c82fd034645c43c341a3831e06641c58de4825b45c40b6812d1c7222cc1fc800303b638ba096c3f9116605b400182e1025a0b2431a85650d76068c0da91711bb6066413888b90b2e12447018e3f0abb19a44588e3a836b0b8400183f9059222cc31a86bb034605b40da818f22e20b420d1c02d0926068a168c38b1c06206c3c788331c7506d616486bb025a0fe4459816d00060b845eb9289020a12bc0da8e0310360d2c3d541b5806e0be4864827b216e027c1c5854f11da0d740da902f018a))) (q (q (ReplayFast.packedGroup 6 0x11560b18cbc88a3058c661444981f232da1edc19f1abd0f66036897e846b124c0edd4af0fb64cca0bec40109420bf2037c48d09263452020c0411ba201bc0ed8d050c5205f20edc3d90a4a01046e8806f03b60f6c6d582351b3a18a4668851f07f630f461a845504fe116a1edc06f008237441ed91ad1b110f6e0ed8cd100de01046e894af0fba18a439883091b3a2a6c6e64235a42a10fc043808b0b2a0b120edc04125da3742037c0411ba215cc28f827f0c5244d411a8d0500de11342288dc107b646940ed43db8a42147c63a406f8a4a148462b80411ba201bc399877e80df149428f8c58808301bc02083db1b5621b46c483411a0a00ac11587c50ace4a0c6a2826f0bb635b21edc06f07b636242b3927b296634143ef87c524ea07ac03343db9b320102037c04107f201bc6e64281850252ca1aac4230503412c1aa40419b9a367402083f9050233441fd803f1b1101062248cd100821cbc3e08dcd07b636242408d05090b00ac11540418062149429183e50082373420c907a8903112466885250a4607ac03384810f821cbc1f2804110163732240c02d045511262928523008e0f943e887df08923414a5983411b5511262928523008e0f9439787c1004608ac1ecd1711b110c262928523008e0fec1f2428188323b9429184b718720fe43478dcc840345ec14e900a83bb0c2442a41bda3722e920ddc9130b6d05f607b828109ad05460a8853b07b205f413e844882fb05f4229806d03f612c425d853f0402077429d81bd02a212f41f48485017e06ec2529219093a42d42aa8480894b052c3d284ad210906ee0a8806d03f612c425d853f040207741f484bd090a1cdc05f817d08a614ec0de81bb2222127435890e10f49127636b870a890b23040be4481a16a419c318444982a214ec0e0417d8a7605440be83d9a51207020bec06d02fa12ec23281fb054a08040a884b10a7e077425e80bf07b2317c3308c6687b32ae463389830bbe305a0bec1510a76070413e817c857b22345c48b7f06d22eba0bec4bb23860f640be817f0a7608040a881fb00da12c429f81dd07d24214897831f05621e9439b80bf05790f661ec81fb00da12ec232849b02d63634296801687b314ec0a8849c83bb137431e844908ca180c0ee420182a208020eec6fd273211e20dec53b097612c40fd81bd03be111c39541bd82a207ec0de853f097612c41f4817f030207741f790f5094907760a881dd03f612ec29f84b107d205fc0c085d500a205bc18f800b07b213742298ae309021e94a3182bc890312f4036873482a312ec25884bd03f601b409c816302ca04dc01e848503be060444e84dd0e92464400b919121de06040bf81af07d214fc17e8465088a19640a886370efa0c347f38fe31fa612042fc474982ca1214877806d02fe12ec01e8163027212c425e83e90c6e00743be849e890b01b42588131026e15d4a3688bd097600f40b28163027212f41f48465090a18b431b817500391d160fa94768e8343bc15b47378e52518a0d8c02f0362013239acc1718ce319415189828e5700e41f840118d0a004479645df83ea177a15ec2bd1739157602b855c8def192c7e145958a821652073c0e721091bbe3148c9a81cf01f403f849a818b03140734115818a0452265c0c509950c3e062830e8227031408946df818a1d02348c0c50d211b4606286de810b031404240c7818a031a189c0c506251466062851881d703140754351818a0d42366c0c51ced02a606280a88d87031464246bf818a304a24cc0c50931117e062845e8d6303146194677818a19da2dec0c50b7919fe062937689b3031426c465f818a245232cc0c5256d18f6062936c8c6303144994619818a3ce2204c0c50811179e06293888bb3031499b45d5818a46022e9c0c522d916de06292b88b67031494245ad818a16da2cbc0c5123516560628dbe8b2703148b44575818a406224dc0c50935157606291188a8b031481e452d818a450202bc0c500ad14a60628fb08073031401c4515818a16b2274c0c5169905ae062816a839303140e444dd818a25da257c0c512e912b6062896c894f031431e44a5818a2582026c0c50099118e06290588873031442c4413818a14a20f6c0c503d910464bd8b1d012e2872203c0c50871100e15d811d055d0fb6a4c800321750a7e247829e877f35ec337833d00da0ae416ac62d15dd029e97488572412271c16a80a6876f43c4a1d439f85d20bac033439d818a04c409b81af07d90e6e25e8512873303142e940e581ca509a1b7c1ef03e21b921adc20720c90d6636686a308250c662d4943e86030314200933f087e0bf416284ad1b7e129c29f888285fb10fc4e242f9818a01b40b484a485a30bd435d85b2859309c486e42c180060edc10f42af80060bfa147c003233108b63b18227844e37b403686bd044e37b40ac8efb0ace3ad477c90b106b6398c778802b051e08b41e8428f844e37b477c932f04ea15bc018806d07f2005430f8cc5036618b4868422d8f821cbc1f3843700da106431689191dc908ae2b383d0844f0f2c02f822b07f20fec7788ef90c32090400b82268457056477d8567055e398c41e87c510461f2c3a687c120be08b4013822b1d6a059c760932d210e4a646d880bb0bee1c1c14790c11a4d08ae77c82c1047a08aa160c04502b20b0477d422d82b2) (ReplayFast.packedGroup 6 0x33ac6c28d790d7205dc6b98083009e200c028404f822233ac02081591b0a00046bc81771ae6020c35c80e90a42147c02780518a0a063c9ec404f901220fc020872f02b236140008d7902ee35cc35c802f0a4a148428f804f1ade10fc6448c8710ae322a027c5250a46011c1f283eb1afe0fe42bb85470ca619e48fb402f81d2000408881590082148428f802f19d636146bc8cbd0d72013c0bb8d73010610143f98d6f031e1414401872f07a21af4696404f805e32f40008d79008212440b18d0c805f0004020802f091a1144037402f81ea00040178cc3009e07ac68a404f82b200046de80e900821484016834d1b42020c3f98405031e36446dc8419009e34bc1e887d50fa61d743f7881708ea35246d6856f216e0a3c0d6402f81ea05640208115005a02bc6668159008200b40578dc70832013c69b802f00a2366c1e8872f0f8241da028c0010a42147c39f81e900a248147ff84b11929045607a8115216203d208ac1eb1a3503d6020856901d2000408881591a0233d465b848d0a024b140598803100e00b439787c7079a0fe4a538cd907a2109a074c0e901ee044422440e98002044408a8111008206c4074848d01ee33d2074c027008202cc1a680f501d202bc6d083011b220fec184908f04cd02be2b480ae836304440ac80f71a01045607b8cea81e30fec184908f0d4102ce0208569022205646808cf5015f103c962400182b200046c28227008214ec0578d5f0d7603dc07880b304da42dc69e40f184fa089a059c5210a3e2cf42878b42815f089c01b8001044e14ec02081591b0a159428e86b300da02cc057826900fa020c0408d731a7a3d7403d87cd1042172c30682830aa500061138001006b00d40db86d08003089c00080f1022a14ac0d88cb907f6343a0d8c45b0a760564020849307b606c41fd8ccd296a33020d8c52b02b201042908d9b08fe11d43f58839049e358208ac22701e2116c000853b008204540d88cbf1a220fec2498d8b038e52d46cf41c78a46147c2508c928363116c291851f29660d34a5a8c6d0fba124c3988cb91a260c24a5f411581e200041fc81c702b2347c6d48ccd07f6366c6e384470b0612a430c80f702b20104290928724ca36d423a87ed0fbe01ec85b8d4281e300041fc802f01e2056c0b481b10cfd000629d81590082147c000802f01e24a4c20b860d08aa056c6228499092609a468f82811a21000629d80410a3e116c8a9800108fe100461e40018082116c8a9853b0002076c08a8d1283b7124c35083db09021f02000c0410a7615a4000849303b5120639783091981000665c8d1100020c2223fc53b02b201046878d8f1b36124c1ed834d1b15116e013802d1971115607887f30dbe054422182c4844f0444675822719aa04440ac8d01005a0104249834d19de14ec1ed94b519e50f6e290851f099a32521a6cd1d2965089e088822719e604446738041090e11c43f588390222056468085650d7650f41788ce321aa33ea113c111069a089c677434d8222339c290851f099a19a48d092b5069a33743208ce1094e0d2c29e8c02844f010408881591a02339c35d85210a3e16a4a5987dd0f9a1cc4410822718c231a442b8c62844f04440ac8d010082121c679853b19ce437423f826d09423374676816707a23362088c1110a3e089c631423581f2529a113c5230962317a0edc51f18c5044602081db0aca120429283db08aa08d408882271aee122c686845b1ae641341388d5e88b714ec1628443209215d2113c53b0a4a11fc22d84a11ae635bc211904d0fba09bc3988d3d07a2059c69641118902115411a853b0082076c2b28525005652d4249847f0906127422d81111a2241341388226893b14ec6c78d130a3e30f41fd81631981120e292852b0942367c82682711ac511fe291851f18d90f46292852326fd04462408235022214ec16285210a3e0f4409d88bd0aea134463a43d18a760b14088839d007604f211ac3db046a01040ed8565090235e4037802b296a36b42288483005649ec1e88da10f8211fc39783091b21115611a804103b61aec22a8d6489070fec6c88db90c5a1a4222ac53b00821924291851f18da12dc63e43db890200fa11ac041091a120c24882351aee416c689423583b6010435c8481046a00fc0ac85230a3e35bc68684a125e631b442b8c72846b1ae429285210a3e00fc68683db0a0e200c39787cd046a108c6b942358222115402385250a460fac6bf857d1a5a080c30e862b09b1076e240815903b600fc6c241db808215a42408159093a366c2528db5094211fc6d481db046a123468f911f1b7a4bcc2ab84d102be164a23fc4a1087e0fc4474847f0a8200e2252c159093a366c0208569090e076c2388da90fde14ac3e388711b791276020848102b2371c24e83fb199a03e42528db5090e11c43f787c710e236f429d929a894b056424e83fb199a01042b484ad1b7a14ec26b84930949135e290851f03b632542668da8895b056402085210a3e21c424687c7100e12b4281449d82b200ac02085690902148428f927b22a636a46da849d1b7a21c424687c10f8e1cbc40383090a063334256c19b094b058c68f449d8a42147c29d84cd189512060ac8481082a371a240c40d082a0fe46bf802b080208ac6cb87c10e5e0c2420b8cc888b7148428f84cd0a7631d2203c4d1080d)) (q (ReplayFast.packedGroup 6 0x3df417a805a826f0ba45d441318556107a08bc2a108d500e60b2813925ee00e436a93a5029100e64fd806d02a200e41ce88f9029100e601c813903d6440c0a881fb037e060447589bc807304dc09c821f0aa2045c8949103220204c46bd9167044200e42628897029305940b181370272087c2a6910103f601b40d783fd08be144201cc4bf026204dc09c821f0aa208844fd8d7b02ca058c13a854d25ee07ac8819101022e07ec0c78149057a2dec2fd8193035e0e7401c837c829306247428fa51f3224147a7411782ca045c0a4428180da119a08bc9fb02fe04c409b813903f603348e588651b1a1aa408b414993f605fc0988137027207ec10f827506f615340a4828108be424218dc3cd063509561758254883f054426d40b180d600dc058807d1b06239c47288fb0006457c85682b10c7e153437d85cd047110662b7807321f21a7a207c1f7052100460088f2c84cf099c2b541e58b5a137a088c5870221074e0ef81d283ab077c0ea40a983ca02a211dc4150475101631687ce87ef077c28c43eb83021ac21a8c3a109dd074e0e9835083ab074c36640a983aa02a218ac2cb06290f96313861b094e11f42e984cf094614521f0d2712322005a0e6cae912c9069e4699223039a069c40740118ce600421edc629160d0f5600192f0876f0edc81c40f7833603da1e8cba718220ddc51043cda29219c46b543998c0617fc3008d0927d10df61f984b307ed0dae0cf80e486bb02cc406434d82b227fa190c62f05710c2690388fb25e201cc90842bf857e4d42076c00321c1023e076808e860f01b487786ad08d50c064308ba685e3052c9a142838c8614c450a42818dd21bc437c922f095d099e17882ef00cd094698f9122847f19842ef423b8732168208cc119277508ae4488538844312dc88d40f78cae4a9a075c0eb22e23b82075c23f01ee3bac7748623082a03aa07bcee9047e088473080f70475089e3069352844308846f5871d1dd1088676f82710056159c1138ee90ade18b42d1859f0afe49242c18ee307f608ac11087c520aa41b41cc85db001a3afc17f835304c908fe11f875f049f07040724249a10e2004996423fa1623ba2113c4151dd10886134827f04fa09d47758edf1cc23afc2b3868c82ab160c828412f913618940974153844a48fc3d08773047d0396110806b124e089c51681f702a60554072940b1451089e110806b124e26bc0a980e51452198422c8a1b00c6177c50882a513ae089c1f08a24844f114c110c153145e05540728a290cc2425c4278851109a20543de882b044228440368927292e28b4133844d10ea2892110c1550fea0daa0aac221145e0554508815300da249c4d7833113c246245198283145a29b4140824884430554508831f0d590556110815281cb0394508822702a612c451680e523362842072c36b096a054c12784b51436054c2588a2d03ee03940aa8a2e82a70c041838a2f00da249c4d783091422054c4fa832710f5054e5188301061228444d7814b06420cb44f0825102a50c861838a2f06020c24508806d10f6249a184cd7b14610c1e5188d7b0602284422e8307144a1804508830114621a248cf80c30612157c4d7866f064e27d2184c3011422467c5188309138e0df444d8a3286130c2450d8a1100d6249c18082a1135e275c031814086130c1c2278a24860f01ac4938301142228c44d78307097e286a183c71700c63602180ca31097a28b20a6c707060221240a6867d10be1b8c30743018e0e20bc42e90d6850718346bd8a310976099a140ca2f145a525c97c881284cf093c517806d04ce249c4eb80bb28d651f44178223109221f45148c9d13ea1e144d7424f849e286a133ca1b04ce093e12794cb1459099e33c8267143628bc0368927067627d44d7866300c6425c13bc8510eee0912133c06d124e286c517829d0b4626bc0318e2921c2271c03691890dde5274519424f80da249c0aa8a2f049e23c44f0415583ee0a944d7815513ad093e8c48a330e1e01b44939241102620ac85c92eb04931ce44eb4227874212dc51884b106520cbc51689f513c219d4796815382a6467a110c333135d07a612b82b883c31b9c1ae41db95ce2e6c2e48b9883a3000c47d41c783c2493a037c27d00de43fa073c68b0e4216cc26f844302d501be316827d068622ac944806b11ce1c8403780e7002d06de22586d7235d06c63888744835b17f42f7417d83f650ba0bbc249045904563a89496822311141f7405d94c22cbc588830716550006000805c81eb000483140f380024f1a078c00124b103a600081d0816700043b540af88f2088423b407ba5b601ec1df860b14ba0c8452c405780ae08e203dca5715ca4b6c19383bf15c101be79d859680a301446278a1f09fe3112028cbe31ec63122027c06d04d203ca020c06d0fb100be3178412804f05448534001a2e204440208001004e00bc6758d79092207ac686402f804e00040888041091a01bc0f58cf4804f0004027802f004e02cc0f58001009e00bc013804100a203d407887cd0fd603a423880b302b201042928521022a02bc6da817d094236a403d841f08c2350c2d3861704ee4c1a08ac1591b7a36b41a6817d1b4103d6027802f004e01042b487c107a903a60ac80411b2202bc6cd405182b2010468a80af1a3d013e07480010222056402085210a3e) (ReplayFast.packedGroup 6 0x6e07780d50036353a077c0d5221a1b5206ac6290daa18b406a91711e7a12dc01c887306ea02a206ac1fb0c5a1c6431492bf07d20b1409780d50c4201bc077858f07ee2aaa077c555098e111c00d803906ce18fa06ac0d500360ac206ac7190c520fa495d92bf087207ec162862101aa0efc2c493750cbd03560688609021612a40f6409983d232ea014cab9005230dc077806b1306018c04c831f01aa305c8778c6301520a945b183c50bda204c3a790c103ee02ec1488c67077e2f2c11292410dba2152077c02909b6026418f80d521de305a04cc0d5182e02a40148c37157201b44c1806301320cec1a28bcb18ce22041228c630eea05443a981a301b90266014806d01aa305c1e78ab9005230dc036898300c6035460b80a9054a43bc5b18c63017607dc1488c67096e0efc04c40ed804243ba06ac0d5157200a461b80a900da260c0318b2701da319c388919b1b0e0a1c63140ed81aa12f43448c6281ab02a455c80ed064e0efc5e540a98152305c014806d130603546318117157200a461b806302822d8a06ac06d130602a460b8029186e2ae425e80ed03ea319c69280630f6e1dc412240a9805230dc55c82a905560a744c18c6516c6018c09880e503de47b4541870717964f8c634409998be054c5e54029805212fc633402980da260c25d8c6303ee026460b8ab9096a317c0149189173a0cc4a0540298976318c38786790132305c036898318d202a41558029164e04ac8af80e4815331a4036898318c607dc63280a904560a7440992f9164d02a65b1806d18c6319415a90e90262488c072409980da260c25f80ed0132116463292ff089a314a04ccc63097e319c036898303ea03b469287bb102a493a017c1df23b5008619f82ab00420862016c3451dc900860b682a5067600a41558727067e0d14036802d08320f5482b9207005e0084024c305036a3a52010c00f0436154416d920720ae0f5487c80210612486c024805b1eda09ac1a5935f1cd9016e7a5826b1d0100be007821b0aa20b6c20c90f9001608cc017805b057e0624457847d01320dd459c40998c9e298ca2d8f2480b7016c1cf8fea805f03ec1eb8dfe805b0aac0584029855602c40b2840d02b20fe415282ab0e4e0cfc19d862d0c42113c10d82190a9e1544006800f096a100488d8431114e0ef401482190042086c2b1920722f60dd41848b63036a486c024866d07a609ac126824b0f823a0473982291cd900a61ba8b26800f01b423587d9005d0016016875d024a001400381290912124c93e874d0e8604741e58029013202a436980ef01aa09a48ec40d587960354039837481df12242498e51005a0a7c034856f07f64034316815481ab3ee41e58e51047a3adc1ba80c58ade1012054c493023a09f48679454813300a4016875d024a03f4002800702520a243a687430c8a02a404c827d0796433c062811d20e5031601b80c48133046c261847b09421914249802d079603cc04c8de71d3e3ab403291a101aa3a8407c80ef1d6503e6054811d034e469a04cc47b094203cc08d84c3092600b41e591d9013203e416c841d234204641388fe685b30f2c18281670632396c16c8f4500d208f481480731f890c661e5856704e238e424f8fdd063220f2182c1b516a103e608e91a728a6003406a86450152046c1c480f9034f0f9491982b881f3214c30b826b0b6a3daa079c49304d203cc8ec80f88233124c1e5901b23422d7207cc27f1d6503ce08d84c3079647646f38e9f1d5a468475080ef89c652b2014c02d0eba0494003812909260a243a68031060a046c01480ef04d247647568eb109a2106c07c8169009903be08e84930052046c976837b00624cbc0778eb104e203cc7f340ef8c8a271c08c92c880534bb4077827d016200a40d3430587960c14997826923b242c4369430589260474a2a42ef9c2e0fec7c4429f8926047402d9455005a0f2c23d84a102ea01a472c4289891e04a2143c15101c9069e13e82b88333095c2eb412b89fa069a076cab90666319a014d29101da35ec098820504ea09f414e82a904d200c41bd816302da019ca30874121761c0c374909100520a1c14485670ae20a7c0cc9107120a17ac3e58f55000e1d74177812a853f105c37f8eb08513058c03385dd033200cc74d4287850e00cc20b86ff20090a1e033803106f60f2c2b8829f060a0a244db82871d590c1624490f3050e3da2144c0670332159c03a925d0b5e07f402d834907f234d437f94548053019c1bd805f1f4e00cc7988e951fa63d6c0149139053e3f9c143c51701e7134417c40298b56159c1dd8029041a441c482877925421f043e587c50336417c3a68823265a4a642e88289050e22d407983050af619745ed437d84ca3312076c41701da00c411a90e120f6012c036816302d2126c15a82af21761ba4375909103a60a6a1bdc71d20510d061f783f10aae52da172c4b508f504f6087803902790b0600182c1001630020e6c1cd01c9099e13382e485db0ccc3f883af0dc64ab2174c0391189029601c80a4859b0cdc16641bf8802111c23241af80c609120a4c68918f904c60a481311af606bc19d803907660d0442584b507d506be13f8149067e0aac0368151007223ec0e0884b16aa06042a993c90a2506261cf82ed045905260988039196504e609b8067045a0bac76d4137826e)))) (q (q (q (ReplayFast.packedGroup 6 0x196032852f074211b40288db280cb01940378c430d8e14bc1d08077170201ac196916713be0b2c31d919e80ef0c7c01c8031118501ae1d08b81064e27ca032c06f0a5e36cc27580650e8e36ca032c22900a1010e0a88c37074211b461c81f5075e1eec3d8862910ae2c1c5db8bef10b630ea012c6612561008e6218c4112f230e47198c36801318a48e3400584da0952000c0231f4600140498f2f041a008c7d1800300ca3f940ac8fe900f2023c7e7802b077638d40228001072a14ec2958fdb00ee0094035874d00124984967806302ca08b408f812114f500960478001072a0fe40118fa3000609a482b8219043608b47f5800b0a9a00943fb83f48003024c7978e35008a08340118fa3000605647f48079011e3f3c01583bb00da12143e080d90e5a03f400082692416526410c9207043608b400682950a9e04041328f7d06a6038c06383210825000603c8e35011e3f3c0118fa302b23fa424280931e5e03641dd820d0f8200ac022872d0006159c6b380a9023a07f48f58043000206440ca80d70206047c08080e91eb23f847be87bb04ea070c1d387a515c903660478fcf00f205647f484850f821cbc03b80751fb63d642e79283086e0f9c7ea40a980463e8c03c822d015201d48df8f58815308b401d808f1f9e01e40118fa302b23fa424287c101263cbc022820d000600ac2b383bb03fa04a4396409380463e8c0b280231f460b047be808f1f9e024c7f5400180ea159c00081fc812708b408081890b8100160b080051fd5024613a949880cb0194116802302ca3e8a032c4eb023a0192047c02300e23e8a032c22d00f2024403240799d22008c0e88fa280d7159c3e587e1105212141fc81ec804700a48b88fcf004608b42498fea80cb2214127406187f2438c1ca402382c638d47f5806500d60fe4011840d08023f3c2f48fd4804701ac1fc8feb00ca058c71a81eb1d22008c6e48fe9023a48c40b38f59241601d42d5905b1f9e0eec86184851b2a068c0fe90830f82036403086b720be01e421081a480d7227c18f81631b923fa4035923103d63a440b3920b01263d642d58075041e3fac0328e35023a359c1dd83cb011e3f8432091291efa18d42f18fd5072a12146ca85590f82181c35b86b50a9615e407a408f8046121c90780d900c2023a049c06d03d63a440b38f5900ea3fac71a90f929324c347e7854d0aa24efc0af81332186014c7f2812b1fc2121c9078063082101ae7f5806502c638d401e8fcf00d63f541ca85e880d707ac7488dc91fd200f47e783bb1fd601940b18e35004601ac2a8926d1fc2121c31991070f821f1482f878d1046024c13482751eb2083c8ee89051fca14ec563939b0c0e10ea049cfeb00ca01b40f58e911b923fa437682491efa3d6416381671e5d023e24391070f8a208c3e0806504d209d47ac807523ba24143bc8db10d3a1e9a035cfcf063e058c71a806d03d63a440118feb007637247f4821f043a0b8417d8f7d0c6a23647f2853b0a5609d47ac808f17823cbc00b804506062b0449b8a8b14da0412019c12300510016002816d1f45001611680331f9e41dc3e582f311fe3df40358fe50152066c002406b82c608b49768fe900663f3c054802520ee0bcc47f8fe10f821f2c7be87cd0e9a01ac04980970009024e0198fcf20ee1f043e68493015200ac03680931fb6108c9738437044d024e0128fe100663f3c47f91a11ef901ae7f480331f9e00ac0358fdb0cd23d64905929880d716a403b83c3084900960128e3502da3e8c0128e3500663f3c081869480cb15a42b28fcf07ba3fa2012d17102063f3c34a8fa3000641dc3e087eb08e6125c3e587430eba009402f848b07821704093813705823cbc10680450e5a01ac03283f9072a0c2c0548077087e3f6a035c09300d63a42054ce9103d608b4249802880d70bcc09b86c91f45013663f9241131900c620b862d002b012c13e82ab046a00c488091990aa200540b180bf119a0a7c3148a8d01d63a247d18fc31f5a04947e0401580d600540b1815b017e1c8409f88ab034e229c1338375098a20da018c03f009608540b182ff006205a4035804d063a005413e8275046a03fc7f68f3d0152164431786210bce06b2054c06b002a058c0b486e90df207248be92e909d2058c28d8ae30151012e0b18169046a00c403590e120f6013402582a90d5a0a92154c06b05521ab431f42a983a60aba14fc235017e233414f42a58b3a21bc87080130096153c68582650c7d0a7e01881630d5a08d4134806b0b3a438402582af0c7e074c17c40ff846a233405fc4b102c61c94019845900d600a405f8621002a174a021c04301fe1cb2148cb11165e4e545954289929e2c6c0318a6084a30d14877424d8d36149a125d19107ea162c84842458a16232a115c03904a108a601c92e28443403c729417d82a200e40be41ed80da108ca6c908883d31cec1ba41b58dd2128c2e941ab8c5a06aa0d3c0150441068e015905c831b2f443604155857a45f46174153885a10bc2a78bc28283193c014405b84e2016a097c485107a375a095c40708f9031e1d983b10b7a0a4c19a80c68253063c1ff412589260b42064c0c90a4d046e6bd891082330d5c28b411783ea07c4498410b8aea04cc0c640fb8072448a07cc039118503ce36c86e10c2903be250834081ab24744a284fd128d) (ReplayFast.packedGroup 6 0x6d4892806f21de2f1a037c4bd026600f40b184b100de11e40da911f08f644942ab85510d4e168425893b70e6600c401181930a7e044433b406f807a0c82018c06f0a7600c2037c031097a01bc0a880b901861b5497680c480df00a40378c191842198405c8be5006205440728c23228a1c14423824c817300c40a880e500de306405c8c1b017e308c25e8c210cc21c140149145231e1ffc33d40bf8172306c3728a9f01ba3034031803102a2039400d802909ea14ec352828323c224449768e52817301bc01882450172307c06e8c0d00620544072836f153e1b942d891ed16ae4c9c15340b980de00c4014872503161abc0708207183212f46108661017e036c343831f0e6602e49e18c2281b717642ae91311b1902e64288777109e1d4c06e8c0d153e00c40c580e10dca018c0a880e5063e05ac19b8243017246ec06d9327162103863728a9f01ba30340318031170e038425e80291842193c13b868081c300c425e903881bb12ec018406f896200c601880e101ba308419e881110923074018806f089e30543878029038e19840e783370616451433d41cf983a00c4037844f182a1b9406e8c210e1e360454f833d102221243308cd70f3e2eeca1d923e838f037481c8b87183a308401886e503ee00a432781ce81c312d460c40dd897e00c2037c031097e308460f86e5183a00a4a4a8317228900c626d8c0d0dca071c00d8c23183a07dc01880e52446204c2f68a9f00c6037407080bb06822d5a018c1c700de0b14390801b03f600e4003917100d600c4115801722660e6c2c484d30ab9071e60e86e5181a308454f8063081e22040e384db01762eec5ab834101ca001c03543418dca025c1508b10867b1b9460e81f727161c242998c1f184613ac14186a3146d0cd604384ca8617307438791710dca493c6c0880d00be430400b830b044645645ab82a100950c5e372924f102620ac35988e111c6307ca3d8611292a17c42f9864d0c8e0d8c846430b8cf21b945c384bb2072193c60e81f7039f12d49a78c18830f29ac9c586e3030d04563309203039e04520cdcf031d3a14ec072819b044105ee8a3817a83970c2c595401b897e1c6425e801b039505de51d89d502ed0b4620b8014859f43ac8c5424d86e609320dac6f903690a0e314909283fb056487641e98fd2005a0e5c15916690706167831683771c842dc412584e204920aac039171500be0fe8c4510f6303a004c3f9083e001e01c802103f6001c1a1801b22e201bc9648b55030205b425b84dd0011001e0018006801307a40aa80c4800f00848cb800902a20b1400381c1088e1862003c0391ff62d540e084eb00420c7c0fd80070aa206ec31681390505001e316802f038213ac0a8803916aa024c84e8ffb00420c7c0fd82830272072c003428382a20d82017c1fb00722d547fd855b03764e9c0a881c109d6008418f813906c100260a882c50c02070401c80b125922d54017844b0b76002496641c1807202c40e04115822a5192093c2d10c86049c1414231846219aa190c5fb0051049e0fa812681b30094049406d80da0362011c06d00450136036804c851301b4144411780da045a04cc06d0131035603680d4803701b400d41bf80da06fa141c06d0505073603681cc863b01b456e431980da154a185c06d18610076036801c861301b4473430580da24ea17cc06d12450bce036934885df01b466542d980da248216ac06d222902b603680ac85a301b429842cb80da261a069c06d01a50b1e0368966858701b44b442b980da250215bc06d127d0ad60368936855301b448e42a580da254214fc06d12b109b6036894884cb01b44aa425580da255a127c06d129509260368938846b01b44af422780da2572107c06d131d0836036899683fb01b44bd41ed80da24f20e4c06d129907160368978838701b44ad41ad80da24a20d3c06d132106960368994834701b44c4419580da262a0c8c06d128905e6036898482d301b4496416180da254a0adc06d12c904fe036891e827b01b44a3413780da25aa095c06d133d04a60368930824f01b4497412180da249208fc06d13350416036899c820701b4495410180da266207fc06d132503f6036898c81f701b44a140f798ea05e45fc40f5811a138496940158e3a05b400a816d01ea43bc26d40f580da08d415c80d90725038e01d82fb02790316000862d018a440c03689111af6105434982030afe36bc43140d984ea2762062c0030ade01b431680c5082a06cc30f8d7b056e20949da404b809618a438d86d5016214ec9df8b348097105c02540798c523abc90d807881af0cb41978ac28163074481a8031014a02c2063c0250153030c1ca409380420d1a047c2ef1f0901de314860d05863c0c11090131eca3a748fd887901ed0096012806580421ab2012cc0d011e01dc18f806d067a0cdc0328093124a26044b181f106ee12c44bd897d0c9e0092049c06500ee0cf404984b100861c44620409380ca01dc19b833d1882310c5c984b124b630e2032c0651879023e0328151187901de04786790e2201940368979187a114c2588076811f023c16a8c40811f01b43378979188219bc33a808f08a61302035c14b00d5023e33787110cea01b403bc3a108da0b14021802280cb1a2403283a1063e11b4316866f03890196032814b0d120c7c035c03101f5)) (q (ReplayFast.packedGroup 6 0x5da021c4590962004401080310086071200ec011004200c418f804102a203941b783af0f761d4c22c845300ca0dfc00e91c880cb010422c80270459018662e833915890106008802100620c7c02083370d12017600880210062068c55f8c7d179a198c2ef4041809631f45d180410282019a025c01100421174018404182ca0042012cab711920ada00ecac501fa0ce462e401980360f22008c065003a12fc01280310032010481c806b00520394054916509f601740728031233e1b1c06180110ff90106018868905a20094018801d089e0064343822318b2068c63e80bd03ea34940d8806b0f66072c86082a122b22d9a012c031003a006416886870446009434481a3179a07d425f84b518fa31b43f28d24804b007425f943a803b18b400b82d10d0e0064162858922e201041838025003a012c9b482a1297a01e453083bf0521012e21b80b10c52183436b81b71c923a7480982b104d20d54720401d802e0b443438019058a0c1c020801d0096112c36b81df03ae032c0678daf0c5e117c90e858d2071012e168868726d218b415094bd00f20a2200ec2d10d0e005c8b88019058a01042c48025003a4da405882a1297a0d34144401d836e064a00cc2d122e243bc22c853b003200747848028803312f4046943a802f18b48b8801908a6012c227801501ba005c03b862f0126018404380750542026c04e80db0a3a494400d84c0813b02c405c409b8032113c00a804b016203e203ac629202602c474e80170c1a0ac446382851eca16ac03a825320be2084a5481748127019400c844f004a114c5548031178a0c9c8d1408780960064227830680ef10fc00c404b8032012c30080e680df00c40728689157e068c031809c8097000c025821f04320064316854f089e00fc00a843f088603640b2816b261201ba025c01908a60c7c06e804b0c5a00642278015087e00fc00180d9088600ec006806f21ce001c0b584d5261218bc28d85550ab62282037c0b104ea01da025c0212399006600c800323e6012c150806f08620034009823680df15542a7890a8097006400191f30542012c04380d325de10c2025c0190042012c001815300e2173c03793e90862153c2ad86ab21a6087c005800f0a8a05ac0ae8093030213540c582dd0376026c0538459274e031a053c62929121c8c5bb862d1fc901be00c808b02d5012e147854f0862061419a4019809610bc36d80870936006402582a11b9e1a1a025c2d10c5a00642e792e9055602940618000803343e400c932f20aa15bc00b800d0732161421a823a803343e416880171a0e173c06e80b10c52006416290ef014e03740308b1a803343e416880170732341c00c80e123e60374058845901da139402582290c1a01bc4e340eda1f20b44317845923e6414c076804b0a3903b600b8701007207ec0f440e18c5e136200cc00f0032041c10e40dd81ba18b403cc0b10c5201e4000826b04e23db206ec5cf089e09a488792d30316110c463816b002a1a1a06dd1df270e08ca05fc5e1233d02a663e8333157d02760188c7d157e068c04e87111b0e02ec47a8290813b31f433281a280df2294037409182aa20c2046c207015100d61e38065056100ae01591711c3d00ae01581591c5500ae71680dd1bae023401a8e27091a00aa046c271018900ae06e8dd7005600d471388430f8a208c3e38807103a1f2c3a680db00760f2c05f85670b864b7443387d720d215243068e2311b2194c062808d05c20bac33c8091033e38341fc809d0a12043c71494070406166c32d889505b503760f580da806b00a401a83cb192d00d606d8567077600d46eb8e2d0052037471185a901c6383406282110c6a09c404886bb07f24134846843707c603bc7104035806a036a06ec3cb017e02342df932b192d02462b383cb025e1f1441180bf1bae38b416485a70b52388c0468091192e12349958e2681230f2c05f8567025e1f144118dd701b638b413887c7103a1954170809081b70f2c71680c501d6387c0928dd71c3e00a40f580eb092638b205fce2d1c02036c05f80ea81b7375c70f8125018902fe0718e0d000a0312054c14b004e05ba037cb2b1662228c9d18b04804f059400ec163096201bc01386290e4a03b425e91710d0e4644014801d036605d429d863706b2225a013c06f0a7614fc25e84b1004e2e945cf8ba70e1a19840548b49072e51ac2fb94eb105a02cc1318636815305440378393040e0344361402782a2081c0b184b100de12f429f80a9004e02fc90f803d2176030c06d84ab06e20b9c24f40bf81ca14ec29f803d017d036e0df86c2804f0544072853b0a7e00f425e84b1040e009c05fc0292176232c01892f306ee22fc1978c7709ea0d3a013c163096201bc013824b015214fc01e84bd040e054485d80c31dca0e52054c06f097a12c4877801c80df14ec25e8ee5015212f403793b708d902a6054806f03d612f401e8163096205449db80bf2322162c1db40a983d600f40b18151017e4edc054803d09620f8410a82a6815307ac01e816302a202a405fc39501733a741b5822081534edc054806f02ae12f4099813b0962081c0a8840923220fd40ef80130172042c18a943a81730bf478840a980de12f4099803d02c612c40a88479036a447c23d85570aa2168405c93b7299202a48c883b6817312c425e847b0266) (ReplayFast.packedGroup 6 0x7400c807b170e094404e93a1025205640358ba702b60cec7728a7720522d1c14e80ec803b0274060801900f62e1c12893a1003a269477284ff0d95030600c807b170e09449d0815b00c63b941688e58813b007400c807b170e09445d3806b0e1a056c0948c4313da07bc04e91ed16960a740e680e70ea901ee0608ba700f612e400c40c180d601ec0ad81f5003204a4060844d175617d43f88a7e81831c4400e815b03ea03049ee82ed134903061bf91a90f6a1ee440f882b005203cc29340ab8cc24f0a03dc07b14f1027600c812914fd01ee0ad81f500f62e9c5758d250f6e2e4c3b881ae80f712f400c401d82a2006600c82c700f6013400c806b013a35ec5d3801d28c20cec5ba878514f5007600e8019175d027603d801916c5007603d801916c60074098806b0bee2e8c389809d106a185204ecba3102a488c00c89e480f701ec05584eb013902ae46a807b803201ac5d1918710321ef403d8b870fea02ac5758a7a81572e8c03d8b87226e030400c80df015611a206fc0190579030600e801914f60a7400c8b872516006c575407b853a007600c810715d9006603581071746057400c826d230e20643de801d170e01ec3fa401d820e00645d1826d03ee01ac6bd8ba7292a054c0a482be80332e8c00c8169170e05746d9831f05a2029200cc01902d22e1c5d1815d00d604fc89b80c113a607e486f88190f7a1fd40ba801b13da20343fd801d264e27a425b89e72606037c23789e307be3cdc264417595d626920b4c0c1003204c414e89d282bb13ac0ac86d511a903065d180c109d613b4087815d03fa1a8c5d0415d91aa0306142804d0032041c060826d026204fa060c06b17461c4c8f1401981822e9c6bd8b8701822e9c5d184fb031e057400c913682bb03045d3815d00360b0a0aecb87174607cc03584fb21be1b1440c40c1974603045c38d93018219e481c40c1818205245d181f300d6061c0ad415380d6041c5d1818704d903060c78ba309f6054c1e480c082a7041c0c78ba309f619e428e815303e601ac86f881310560a740ae946b1695057633c8649036640920a9c1cd25560afc756414b8cc60cac84b410780d6056c5d1814b00362e9c13481f7030e0c7c083414ba7ae052c275815315421ea4174415382b2052c27586d4829750845d14149863e51820a0d34b10f900ae20b802a825f0a1401a412584d20492096cd7b1dc904a629d809d82b21b5204dc123013901de03b8097013504968778042803b19e400d850d1af6007208fc2690085046e001900a822f310c2e4810482230964302410f850a0132016c105156a044408b831f06760d145e48c510ece198c5ca867d005a21144028b60805b045c01681111736043c627815114460a7400083811645045e08790ef189d044608793b7189d043e297802282170cfc183410984d200d2083d4610085001e0038230820b001c61f406d800e01b2081c007023503f600381168133001c04c40f7800e2b02077c007165903b600381da81d3001c1b240e7800e06f2070c00704f50376003812c81b7001c16b40d9800e0c62069c00704bd033e00381088197001c9b940c9800e0d42063c00703c5030e0038a08817f001c2bf40b9800e41d205bc007194102c60038a4a8153001c65240a7800e069204ec0070251026e003811e8127001c0824087800e301203cc007195901de0038a5080eb001c5b4406f800e3202035c007174901960038cae80c3001c648405d800e2f7a026c0070cd5012e00384290501010e00382a680831aec0004025968a29540954023800e136a010c0b703cd00761b68ba6802f001c1404015a71a13ca008c16908de040a003c011002e0d0c010801d002a001c00c80c4803b12fc00bc011004200c418f802308b2005c34481a2802f004418f80210062008c22c8149096a0044010803103ea008c22c831f0e2234943dd8815002e490463640178022008401881f5063e34943dd88150e22008c22c801d28220094026801701ca012c02e833700662e8a00bc02308b2113c00e8011004200c418f8017234a0f6c34487b30f461eec0fa839118b231d45fc80f7017a42940748ba3028a0cdc5e6402580220084018831f282219240144023803a00440108031063e001c072836f017e01041c783af0f6e1ed4424881f008612c4011801d00220c7c0108031000e039405f804106de0e3c1d787b710921ed440f8043096201ac00e8011063e0084018800701ca02fc020836f071e0ebc3db88490f6a207c02184530f761d4c0308065004a192ca39404398fa31fc1bf80c90051010600e8011004200c418f800701ca02fc020845300de30f2020c0110042001c072836f002a007408e8031063e0b142588029024601041d780430f6e2124012806b832a4ef40bc402580220084018800701ca0dbc18f801d023a00541628041075e1eec3a984b100ca009455b823f18a9009600880210062001c072836f063e0ebc3dd8753002a0b1425883390b3229e4012828906b60a840cb406595860ce462d404189621b7438881951882316c6388ba7087a0d6c5e7401d80220084018801d0e2e1c441c78ac3032a31f41f4845308b2009c01480e518b6005462084b100ca018c63888dd04110076020845902a2039400e8029008600fc032c459004e00540a8862d08a602c40cd80ef0a76))) (q (q (ReplayFast.packedGroup 6 0x206199812900be024a008c0310e2200dc0a88129002203dc07e806306660ebc04987b71092017e4358028802300c401b8011063e0544698874b01c9004602f8031006e0fe4772801100c60a8c01b83f900620ca40468a86802312c40188043009a054409480810666020c97d874b05f20b6412b932708160b4c23e81ad00223eda041c4b102521edc424887d01fe21ac0d340818062054409483f9060a0aa40f883ab011a0ad203fc6850426085416685610856008203dc3f9021501e6534829d14e101ce324949480b70fe4772800080af285c993819909ee015c6d982ad064e0dfc5f04057949a0dfc6584049859607f201ac04d026200d201bc3f900450096021926b0099007e1348043001b016c1028269006e01ec0ac800d082e015c19f89ff217600940ab80e3007604cc04281e1003e077c2009126804b00dc02b833f231200942978049002601e4172811880af00dc0ac927f04d2016c01b807b004a12d40248269295614bc0ac89c10a3a232c057832102ca015c06582f31d55016e01b831f040a003420b90bb00e601e40ab807f29ce0784042803b03be060c02d407f80f2003410290bb0dd24244134913c80f300dc10290bb0dd61b9c13480250a5e105c00991331b5e0b941af80f501b101ce18f9461009215b202dc40117cd015e0388ae2806f09a401a8037004a14bc00b40258976016c01284bf00f1009620b807f004a1724039841500ad009602d8081097609a401a84170106025c0488019004a021a048c269006a0e0401281031d21021e0068003010d020e106801b020101fe25d8abe80b712ec55f805b010212ec1348035096a003420b807f0032020c053833f012e0094043c10304c1020e2e480030206015a03fc3870662192c03f85c9029901fe1c38029016e029c27f81230156025c3b081a880b7020425d84b500b600a403280a701ee462404b81ef00320e0419881230c9e0bdc3cd87990eca1e0c0d085a5035209cc0b980a909d6091c8b7808680b7020c04084bb04d200d420b809100324624080809703de01fc647805b013901fe19f800d082e32ec20a807f0001027643a8c8e81230e0406240838cf2020425d84b502b206445668ad505aa025c3309189158e006409183810c9e020c822884f0eca06a40d084eb02e6331c54b4083a3124f8c53e4081897612d4024800d082e26d452084bf149a28e4040831f06620cac00c89f90f4a050c894914881030124058870d277a213c42287f90f3a02040419461149d020e0ac85c90c923f12040c33f067600644fc93e5242e0ee450382bb2992291202dc0bd2141012600580810092105c19f80f88093020400c81ff02b209a410d94990a9e154404e8b5506ce16dc02d804881030094084400b84d2002c01a404f99d2005a01bc00b001a09a465d910f19d10096005802519d2074408f90ef002d009601b804e801709a4021800b0cf23b94183802500020564134800303a2415c00c921b1d5101f619f801880ef0b4472b4025804a0c7c03b82690086518403e4077804a0c7c1688293001609a403b831f000201fc00682690086081485d86e921225184877815901f217949c991ef07be0c7407b8269008608140ac800d1d5e39c42e489b9027a2a3c16a8303022a39fc56781d308c501fe006826900ae09c41308077806e0204048402584d2010c149802502d60cfc0b281d502720062012c269008601dc03f802480ef2434012c077004901fe14a8269215a020403d8afd001a09a42a7821706f901de0ac909e804b0b44062401384ce004a005c269008635ec1348043004a05b401283b3076201fc041815904d243e482b819d0006086c10c803523de00642a6800b02720fcc98e80d10625009601282d102f90096877810915863b94006826928c20b4402b82c519760e2c13080770b92009204ec07b1705020e1688023023e09440418129022e3b9402b8ac28107008c0948c43022e01ca03fc269025a010a039c15904d201cc001801907063fa203ec2d1022e015c08b810503da0494557917f292d015e0ac800d1cae3f02006c159001a09a4021820b0e520fb40b3805721de0b0400180490032016e0c4807d00b63dfc1378f4680fb062473d82f51cbd003603e858f00a6433400680d880fb003413480170dae00d202bc269008608141348035052e010c03d90af0aa2153447d803703d6020c02b807f015a04d415782df0a51015e13481eb11f600d414b8299215e15340b3807d00ad020e1348035052e0a64857854d11f600dc0f58167061223b411c807d92060aba009c2af00310036134800d0432000c021906104d2010c00682190006020c10e854f0a9a01f401a82970dd20ed4009822f022646d2009c26900861c7c16888c70472004c21992e901ca2ffc062400d84d200d414b804305a2231c005800d007602741da80b5040208e4157855517e20c3a05ac2690f4a010a04ec03b04d2010c16887a5040a046c85d408381061a0a03ec2d101f209a402181ff006a0a640ce83b302360c4482b81e5037101ee856803711f615340a1807b05de0e2c05a80ad04720d7c03e86f3053600d203dc8fb033a050c856854d006e0b440ff817f260a015c375803504ba0552035d223101e42fc40687a309fa14dc92389010806006200ec3850001006601480190976006403d8b8721de) (ReplayFast.packedGroup 6 0xbec00c401785c2086a003c02d207209d40018417014a12ec0168215009a3e6c0038157003a038c2ba86d5002e22ec594808b2439005e018878b149217e401c9162800f000c20b804d1f3600c410a8275014a12ec0169133000e0374088802503821e2c52485f922c64f240174007882e000c899804d04ea029425d802d053201440cc822f000e00040178685042a00842b08017009647a403f4051809a00c43c58a490bf2458c75c803923ea2a041998327176900e6018878b06fe2b641998056805f00c437a89a8805b000c20b80a5006212ec09380c9005a007430986d500621a240328d31196100b6001840d0052004c17288ac8013035c018400382da000c03080088007002400181d1005a0b8401c833b02622e0c13c8138805b00b40338022805b00240338003025200b4128810505c20cec005800106020e144e38121135a27cc14e878500690026017800900ce0c7c0a891a2805f000c170801500ce000c01f802f002203a407084b700aa1f8a017c06700060b8418f805d006200bc00d8050805f00c4093810505c200bc000902707a10146159805080bb000c03382e102520acc000405180ba1edc3cb8c4300a23f2c6d986510882287a033c00300e20b8400a813905ca018e1ba8028804b010c026825706be1bcc012400380060062030c3450021017e0088aa880bb0e9c97d80fc80b700442364049853a00d200fc01f0015011609884bb006a03dc0248abf0e26011415481f7029e0b3a022c4bb0092017c55f80351af62b0c15b813100b607cc07b85f704d20fe405d805d09fa488c03593f1244a233c40685c5012a011403490c10e7a4e0c146405d81ee1c4c2fb8397151e198c02e880d102602cc41580f280bb03dc0a7918680b707cc07b85f700b603dc38985f7072e04f406a82b50cc6017440690c101e202cc14582490d32091c97480fa80bf03dc55f8713006a17dc0988205072e0cec0208d7b028642ec56186e921e2088c25a805f03e6018409e80d504920ae429a869b0cc20d72030c0f70bee016a02fc0f70bee0aa402dc8550f12525a024c4bb157e518419d84bb0036034c561871f006a03dc2fb813102b20e5c02d82a9056a07cc331804900ba203405986970d9d012627584f10091017686f80f680b7462400c946106760c7c00d8ac3026203dc0148e75150e193c0bd918680b3005407540539cb208f47a1404f896a447c20688968083005416887a4806b01346bd8a6f009a089c01a80e503de01045b38b6b16c601d41138187292a0cc4324801923122db2020c04109762d6a020c04d04a2004200ec01d0976005409d81331c2a462402680cd0aea4124027403d80ba2f6409b8b4f24522f7201dcfa31f863f047ba80051ea1009e05f827504820a6a00ec0390a760074008801b0a39007600e812d0a7613ac00a8039231235ec28b8c43004e0a7401d8a1f00020dcc5f9827525d100ee082803b038604842fb85428077310c082803b188e473c5af403b988604145d880412929009e082800b1642072458e8073163d0076082853b09d6010c026803100720074093801b08da36cca118d3118990076082871509d6005408e80391a8e145c2ba932702e218ec1d49155075a0f6200ac01500b600542008026802b00f425d816300b2017c00b80530072429c25a949902be059401d80e304ea1b0c869806d2082302c85d81df08861544a3086e7003a139c00a936b01460e94186405f882a00f202cc40d007b00f402f805382be0594a4c8039214e00ec07182750d86302c14b805300b245ea02fc16302ca006402f80612206064c04782e30729018602f816502ae01840318011009a12f404c82c480c735ec008405f81c6017a030c31b243d017e881805f02ca00e4a4c8275009a5184a7388a90001017e881949902c60a7401c803b00be219412d81df021a2f9a02fc0190112000202dc401004500762218494802300dc258801d002200dc0a8812900be016c001887e80bf00740188043009a0044561803702a204a41fc8ee500b6507443f8199264e095c320805f06fe328c64f8be119560c9c1d1405f948628f43c583a3148d007601b91ff006e00749db8018803b0044561803702520fe40058bcf165e01bc638801d053a2daa00ec5f7064605149ea82250cce1e840ee882b208e04aa008c03702a204a41fc8ee50022007407b93b700320cc405c80291f8605b40b28e5900ce018c04d401d806e0a1c02f870d002200dc09483f91dca00740f791ed00f64edc14e806116d901ee01b83f91dca002c03d806102522cc203dc07b00210076008803707f23b94005801d276e04a4030829e803b017c008803702524edc14e801d046a020425880fe810317dc00c8331028100760088037276e00641fc8ee50039018600e801880bf00dc008812907f23b9400593b700be01e431c94eb09622b3a02fd3b7003200740a8812907f2002c4e382a913724edc14e8019134651ac32580bb105e53aca3e88491366088c64e89a70cc60c949b04011806e054407283f91dca00dc026801100be00c43888151025207c402d837f00c20ccc6f8809f04461ee4415887501020b6404c820e81030ccc151406180620dfc0948ac480bf00c43888151025203dc07e8333075e37c43db87bb044621243a980810672020c02f8060810700c404c80c30001)) (q (ReplayFast.packedGroup 5 0x8140b7801700261544032400781b60004008805f1dca00fc00183310ded0006021807d0001001639d80028003010c877801f0002036c0d9400180860094013805502b245c406d8037000201340208031003a008425a802f000e0cac050802b1f823eb402385c70f85000602a81f7292e204442480210002001401a800f829600e2002c055292e2044424800502965254324800e8003010c02a800100f22b0c00c864909f2013c0c6402780860094016803b01b6009c0048649004200a41958fc28043010c10282d100421e943748052800300040974055800203ba029c00107d9014600089c6809f0004067404b8002012a00bc001002d010e0008042809b00043d64049800229a2022c00105490106000829e807f0004590403d8002099201dc001168500e60008afe806b00045a2403180020952017c001049d00b60008a648053000457d402780022d0200ec001039100660008a62801f000457c400980022cda003c00102c100165978001800a001c1838005003a00447728007000209d413e827f021e3f047448f51265a1e043e48485007e3eb2000c27505a2001c00280a5003246cc007802700220024a30803d000200e41988860804f006c6bd8031021e0cb403080290075003e2b780c7048234e402885810026003c7804019800e001400c830700b5008616887a5004200ba00cc02d05a2001c0528275000a35ec00d8031021e00640138035007712f45c0403598860c9c00089cb00ae18ea016c011097a00141688275002235ec087803f000e006401380290062006c052803b064e0104022802d09e600d2022c9fd06fe0da44f74041800a0b4413a80111af6043c01f80070032009c014801b014a459c02b8021140a12dc022403b800a0b4413a8011021e00fc014801b000e02944d4814f005a00d628b84b700aa0882014c395096e015200ec4bd000a008a003c0030356001620a8417000a00540264005800e019c877804d074209fc1348205004a012402090bb0dd200748488275004200ec000805300ee381c35d8565000a36c441487af071a00d41128f24803b001c0248067040a42ec374804d004200bc0ec8557003a013c014404d882e01340038067007a08148998daf02de051c0098f0100ba09d4354835e809b019c02682e5081a018a022c04d08f60dd2003c4bf04fe001a020c285008900f61708040806b0a1401e4027804e00d200ac2e1002901661708058803300d47cd801880cb0b84178406185c20de202ac0550069017617086be80af175c00c405185c2440a026c2ff0031012e170888880730b84542402fa24a0062016d327006900968c480188043) (q (ReplayFast.packedGroup 2 0x140218009009a00f4000800700824e94028800f00620cc422b8044801f0024003801b00810026002804301b6008c00880550002005420b87a50096016400494971022212400793a500660142007c055006a003c0244009808600ec00493a502460142001c68f0005004600280078086001c20b8001002a) (ReplayFast.packedGroup 0 0x860004006800b0003000400284bb0005001602190ef0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28994 : (runProg 6 (evenMask 217) (s28994,get4 s28994 0) p28994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h52 h76 h82 h84 h88 h94 h102 h104 h106 h108 h122
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s28994 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R Z7765 u122 122),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),Z5128,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5692 u106 106),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u127 Z2840 127),Z6781,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4164 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1118 88),(R Z5235 u84 84),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2141,(R (R Z5814 u38 38) u102 102),Z2141,Z2141⟩,⟨(R (R Z3095 u44 44) u52 52),Z6969,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z4628,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,Z5352,Z1341,Z1341⟩,⟨(R Z2369 u38 38),Z6095,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3263 127),Z7131,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4866,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1517,Z5528,Z1517,Z1517⟩,⟨(R u113 Z2622 113),(R Z6560 u52 52),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,(R (R Z7587 u94 94) u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3810,(R Z7840 u52 52),Z35⟩,⟨(R u82 (R Z915 u81 81) 82),Z5155,(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨(R Z1893 u38 38),(R (R Z5723 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6820,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4252 u84 84),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u88 Z1212 88),(R (R Z5261 u84 84) u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u108 Z2217 108),Z5857,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),(R Z7015 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z466,Z4756,Z466,Z466⟩,⟨Z1395,Z5380,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6166 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7304 u52 52),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z692,(R Z5057 u84 84),Z692,Z692⟩,⟨Z1606,(R (R Z5554 u38 38) u102 102),Z1606,Z1606⟩,⟨(R Z2697 u84 84),Z6615,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3577,(R Z7639 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3849,Z88,Z88⟩,⟨(R (R (R Z993 u18 18) u24 24) u52 52),Z5179,(R (R (R Z993 u18 18) u24 24) u52 52),(R (R (R Z993 u18 18) u24 24) u52 52)⟩,⟨(R u104 Z2006 104),(R (R Z5759 u38 38) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R Z6845 u52 52),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4404,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1254,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1254,Z1254⟩,⟨(R u108 (R Z2289 u106 106) 108),Z6007,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3198,(R Z7071 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z525 15),(R Z4778 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1433,Z5413,Z1433,Z1433⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6338 u52 52),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3353,(R Z7395 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z722 u94 94),Z5076,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5606,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R Z6697 u122 122),Z2750,Z2750⟩,⟨Z3632,(R Z7685 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z147,Z3879,Z147,Z147⟩,⟨(R Z1071 u81 81),(R (R (R Z5199 u38 38) u84 84) u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z3024 63),Z6889,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4517 u38 38) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1288,Z5327,Z1288,Z1288⟩,⟨Z2342,Z6051,Z2342,Z2342⟩,⟨(R u63 Z3238 63),Z7108,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z605 76),Z4815,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1499,Z5472,Z1499,Z1499⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6499 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3454,(R Z7450 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5106 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1770,Z5652,Z1770,Z1770⟩,⟨Z2797,Z6727,Z2797,Z2797⟩,⟨Z3670,(R (R Z7720 u52 52) u94 94),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3747,Z7770,(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z5135,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 Z1853 108),Z5706,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2852 127),Z6791,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4191 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,(R (R Z5240 u84 84) u106 106),Z1142,Z1142⟩,⟨Z2145,(R Z5819 u106 106),Z2145,Z2145⟩,⟨Z3106,(R Z6979 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z426 1),Z4648,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z5359,Z1366,Z1366⟩,⟨(R Z2374 u38 38),Z6122,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3267 63),Z7141,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4872 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1522,(R Z5535 u106 106),Z1522,Z1522⟩,⟨(R u113 Z2633 113),(R Z6567 u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3542,(R Z7602 u52 52),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R (R Z7852 u52 52) u122 122),(R u1 Z40 1)⟩,⟨Z937,(R (R Z5159 u38 38) u102 102),Z937,Z937⟩,⟨Z1911,(R Z5736 u106 106),Z1911,Z1911⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6826 u52 52),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z287,Z4316,Z287,Z287⟩,⟨(R u88 Z1222 88),(R (R (R Z5268 u38 38) u84 84) u102 102),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u108 Z2224 108),Z5865,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),(R Z7031 u52 52),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4761 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1401,(R (R Z5384 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6250 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7332 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z696,(R Z5061 u84 84),Z696,Z696⟩,⟨(R Z1628 u24 24),(R (R Z5558 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),Z6623,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,Z7646,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3860,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,Z5186,Z1025,Z1025⟩,⟨(R u104 Z2013 104),(R Z5773 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2977,(R Z6860 u52 52),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4436 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1260,(R (R Z5296 u84 84) u106 106),Z1260,Z1260⟩,⟨Z2316,(R Z6019 u52 52),Z2316,Z2316⟩,⟨Z3211,Z7080,Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4785,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,(R (R Z5422 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6435,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3376,(R Z7420 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z728 15),(R Z5081 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5616,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2768,(R Z6704 u52 52),Z2768,Z2768⟩,⟨Z3639,(R Z7689 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3886,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1076,(R Z5207 u84 84),Z1076,Z1076⟩,⟨(R u104 Z2081 104),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3045 127),Z6895,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4564 u106 106),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1294,(R (R Z5331 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2347,Z6062,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z7115 u52 52),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4825,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1504,(R (R Z5478 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2549 49),(R (R Z6522 u52 52) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z7478 u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),Z5110,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1789,Z5659,Z1789,Z1789⟩,⟨(R Z2803 u102 102),Z6735,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3686,(R (R Z7730 u52 52) u94 94),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R Z7793 u122 122),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5139 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1858 108),Z5715,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),Z6808,(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z247,(R Z4208 u84 84),Z247,Z247⟩,⟨(R u88 Z1156 88),(R Z5247 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2155,Z5836,Z2155,Z2155⟩,⟨(R u108 Z3116 108),(R (R Z6989 u52 52) u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z441 65),Z4692,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R (R Z5364 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2390,Z6139,Z2390,Z2390⟩,⟨(R u63 Z3271 63),Z7159,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,(R Z4883 u106 106),Z676,Z676⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5541,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,Z6587,Z2645,Z2645⟩,⟨Z3559,(R Z7629 u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3829,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z961,(R (R Z5163 u38 38) u102 102),Z961,Z961⟩,⟨(R Z1920 u102 102),Z5749,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,(R Z6833 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z296 u102 102),Z4340,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5274 u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5871,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3175,(R (R Z7035 u52 52) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z486 76),Z4765,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1409,(R (R Z5389 u38 38) u102 102),Z1409,Z1409⟩,⟨(R (R Z2475 u40 40) u44 44),Z6280,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3320,(R (R Z7352 u94 94) u122 122),Z3320,Z3320⟩⟩,⟨⟨Z706,(R (R Z5066 u84 84) u106 106),Z706,Z706⟩,⟨(R u88 Z1649 88),Z5587,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2731 113),(R Z6662 u52 52),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,(R Z7657 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1044,Z5190,Z1044,Z1044⟩,⟨(R u104 Z2063 104),Z5788,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2984,(R Z6873 u122 122),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z346 79),Z4460,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1267,(R Z5307 u84 84),Z1267,Z1267⟩,⟨Z2328,(R Z6027 u122 122),Z2328,Z2328⟩,⟨(R (R Z3226 u94 94) u122 122),Z7097,(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4792 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1490,Z5443,Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z6446 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z7431 u52 52),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),Z5087,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1735 u38 38),(R (R Z5624 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2778 u38 38),(R Z6711 u122 122),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3645,(R Z7695 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4016 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1096,(R Z5221 u84 84),Z1096,Z1096⟩,⟨Z2104,(R (R Z5805 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R Z6929 u52 52),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1301,Z5336,Z1301,Z1301⟩,⟨Z2352,Z6078,Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R Z7119 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z618,Z4849,Z618,Z618⟩,⟨Z1509,Z5511,Z1509,Z1509⟩,⟨(R u113 Z2573 113),Z6538,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3510,(R Z7488 u122 122),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z761 15),Z5116,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,(R Z5665 u106 106),Z1813,Z1813⟩,⟨(R u63 Z2808 63),Z6739,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3710,Z7735,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R Z7814 u122 122),(R u65 Z28 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u84 84),Z5147,(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨(R u104 Z1863 104),(R (R Z5719 u38 38) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2886,Z6816,Z2886,Z2886⟩⟩,⟨⟨(R Z269 u38 38),(R Z4232 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1162 88),(R Z5256 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2210 u44 44),(R Z5847 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3127 63),(R Z6998 u52 52),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4716,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,Z5372,Z1390,Z1390⟩,⟨(R Z2398 u102 102),(R Z6158 u52 52),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3291 127),(R Z7169 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,Z4900,Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5548,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2687,(R Z6592 u52 52),Z2687,Z2687⟩,⟨Z3568,(R Z7633 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3842,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5174 u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1989,(R (R Z5755 u38 38) u102 102),Z1989,Z1989⟩,⟨(R u49 Z2930 49),(R (R Z6838 u94 94) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,Z4376,Z300,Z300⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R (R (R Z5278 u38 38) u84 84) u102 102) u106 106),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u108 Z2285 108),Z5959,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3194,Z7062,Z3194,Z3194⟩⟩,⟨⟨(R u76 Z497 76),(R Z4772 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1424,(R Z5401 u106 106),Z1424,Z1424⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6290 u122 122),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3325,(R Z7361 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R Z718 u94 94),(R Z5072 u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1659,Z5598,Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R Z6691 u52 52),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,(R Z7677 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1053,(R Z5195 u84 84),Z1053,Z1053⟩,⟨(R u104 Z2073 104),(R (R Z5792 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2990,(R (R Z6882 u52 52) u122 122),Z2990,Z2990⟩⟩,⟨⟨Z364,Z4484,Z364,Z364⟩,⟨(R Z1283 u81 81),(R Z5312 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2338,Z6039,Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z7103,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4798,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1494 u94 94),Z5463,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2532 113),(R Z6482 u52 52),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R (R Z7441 u52 52) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),(R Z5095 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5637 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2788,(R Z6720 u94 94),Z2788,Z2788⟩,⟨Z3656,(R (R Z7704 u94 94) u122 122),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4136,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1106 88),(R (R (R Z5226 u38 38) u84 84) u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2131 u106 106),(R (R Z5810 u38 38) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,(R Z6945 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4612 u38 38) u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u82 Z1316 82),(R Z5345 u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2360,(R Z6090 u52 52),Z2360,Z2360⟩,⟨(R u127 Z3257 127),(R (R Z7125 u52 52) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4859 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1513,Z5521,Z1513,Z1513⟩,⟨(R u49 Z2608 49),Z6555,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3517,(R Z7578 u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z768 15),Z5123,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1818,(R (R Z5676 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u63 Z2824 63),Z6746,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3722,(R Z7756 u52 52),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R Z7766 u52 52),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5129 u38 38) u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z1850 104),Z5698,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u127 Z2841 127),Z6783,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4176,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1121 82),(R Z5236 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2142,(R (R Z5815 u38 38) u102 102),Z2142,Z2142⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z6970 u122 122),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z4632,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,Z5353,Z1343,Z1343⟩,⟨(R Z2370 u38 38),(R Z6098 u122 122),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3264,Z7133,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1518,Z5531,Z1518,Z1518⟩,⟨(R u113 Z2623 113),Z6562,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3531,Z7593,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R (R Z7841 u52 52) u122 122),(R u1 Z36 1)⟩,⟨Z917,Z5156,Z917,Z917⟩,⟨(R Z1894 u38 38),(R (R Z5724 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u104 Z2897 104),Z6821,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z275,(R (R Z4277 u38 38) u102 102),Z275,Z275⟩,⟨(R u88 Z1216 88),(R Z5264 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 Z2218 108),Z5862,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),Z7023,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,Z4757,Z478,Z478⟩,⟨Z1396,Z5381,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6234,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3297 127),Z7305,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z693,(R Z5058 u84 84),Z693,Z693⟩,⟨Z1618,(R (R Z5555 u38 38) u102 102),Z1618,Z1618⟩,⟨(R Z2698 u84 84),Z6616,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3589,(R (R Z7640 u52 52) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z995 u24 24) u52 52),Z5181,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u104 Z2007 104),(R (R Z5760 u38 38) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),Z6846,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4420,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1256,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1256,Z1256⟩,⟨Z2295,Z6015,Z2295,Z2295⟩,⟨Z3199,Z7072,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z530 15),(R Z4779 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1436 76),Z5414,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2509 49),Z6343,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,(R (R Z7396 u52 52) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R Z723 u94 94),Z5077,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5607,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R Z6700 u122 122),Z2753,Z2753⟩,⟨Z3633,(R (R Z7686 u52 52) u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,⟨(R Z1072 u81 81),(R (R Z5201 u84 84) u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R (R Z5798 u38 38) u102 102) u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u63 Z3025 63),(R Z6890 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4519 u38 38) u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1289,Z5328,Z1289,Z1289⟩,⟨Z2343,Z6055,Z2343,Z2343⟩,⟨(R u63 Z3241 63),Z7109,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4816,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1501,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1501,Z1501⟩,⟨Z2541,(R Z6511 u94 94),Z2541,Z2541⟩,⟨Z3455,Z7451,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z750 79),Z5107,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1771,Z5653,Z1771,Z1771⟩,⟨(R Z2800 u102 102),(R Z6728 u52 52),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3680,(R (R Z7722 u94 94) u122 122),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,Z7783,(R u65 Z19 65)⟩,⟨(R u79 Z794 79),Z5136,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1854,Z5707,Z1854,Z1854⟩,⟨Z2855,(R Z6792 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),(R Z4196 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),(R Z5243 u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2146,(R Z5822 u106 106),Z2146,Z2146⟩,⟨(R u108 Z3107 108),Z6980,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4660 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z5361,Z1369,Z1369⟩,⟨Z2377,Z6130,Z2377,Z2377⟩,⟨(R u63 Z3268 63),(R Z7142 u52 52),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4874 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1525,Z5536,Z1525,Z1525⟩,⟨(R u113 Z2634 113),Z6571,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,(R Z7604 u122 122),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z938,(R (R Z5160 u38 38) u102 102),Z938,Z938⟩,⟨Z1913,(R Z5737 u106 106),Z1913,Z1913⟩,⟨(R u104 Z2902 104),Z6827,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z290,Z4320,Z290,Z290⟩,⟨(R u88 Z1223 88),(R (R Z5270 u84 84) u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2235,Z5868,Z2235,Z2235⟩,⟨(R u127 Z3164 127),Z7032,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4762,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1403,(R (R Z5386 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6254,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3316,(R Z7343 u94 94),Z3316,Z3316⟩⟩,⟨⟨Z697,(R Z5062 u84 84),Z697,Z697⟩,⟨Z1629,Z5565,Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z6627 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3598,Z7648,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1026,Z5187,Z1026,Z1026⟩,⟨Z2029,Z5779,Z2029,Z2029⟩,⟨Z2978,Z6861,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z341 79),Z4440,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1262,(R (R Z5297 u84 84) u106 106),Z1262,Z1262⟩,⟨Z2318,(R Z6020 u52 52),Z2318,Z2318⟩,⟨Z3217,(R Z7081 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4786,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,Z5430,Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,Z7421,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),Z5083,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1712,Z1712⟩,⟨Z2775,(R (R Z6706 u52 52) u122 122),Z2775,Z2775⟩,⟨Z3641,(R Z7691 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z3938 u38 38) u102 102),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1084,(R Z5209 u84 84),Z1084,Z1084⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5802 u38 38) u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z3049 127),(R Z6898 u52 52),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4576,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1295,Z5332,Z1295,Z1295⟩,⟨Z2348,Z6063,Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7116,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4837,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1506,(R (R Z5479 u38 38) u102 102),Z1506,Z1506⟩,⟨(R u113 Z2568 113),(R (R Z6524 u52 52) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3465,(R Z7485 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),Z5111,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,Z5661,Z1791,Z1791⟩,⟨(R Z2804 u102 102),Z6736,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3697,(R (R (R Z7731 u52 52) u94 94) u122 122),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R Z7794 u52 52),(R u65 Z24 65)⟩,⟨(R u82 Z907 82),(R Z5141 u106 106),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1860,Z5716,Z1860,Z1860⟩,⟨(R (R Z2883 u24 24) u40 40),Z6812,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z249,(R Z4216 u84 84),Z249,Z249⟩,⟨(R u88 Z1158 88),(R Z5248 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2156,(R Z5839 u106 106),Z2156,Z2156⟩,⟨(R u108 Z3117 108),(R Z6990 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4696,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R Z5366 u106 106),Z1381,Z1381⟩,⟨(R (R Z2395 u102 102) u106 106),Z6147,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),(R Z7160 u52 52),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z679,Z4893,Z679,Z679⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5542 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2678,Z6588,Z2678,Z2678⟩,⟨Z3560,(R Z7630 u52 52),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5164 u38 38) u102 102),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1922 u102 102),Z5752,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6835 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4356,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5275 u84 84),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u108 Z2276 108),Z5872,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3177,(R Z7036 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z488 76),Z4767,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1412,(R Z5390 u106 106),Z1412,Z1412⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6282 u52 52),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3321,Z7356,Z3321,Z3321⟩⟩,⟨⟨Z710,(R Z5067 u84 84),Z710,Z710⟩,⟨(R u88 Z1650 88),(R (R Z5589 u38 38) u102 102),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2732 113),(R Z6664 u52 52),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,(R Z7664 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,Z5191,Z1046,Z1046⟩,⟨(R u104 Z2064 104),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2986,(R Z6878 u52 52),Z2986,Z2986⟩⟩,⟨⟨Z349,Z4468,Z349,Z349⟩,⟨Z1268,(R Z5308 u84 84),Z1268,Z1268⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨(R Z3227 u94 94),Z7098,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4793,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1491,(R (R Z5445 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2528 113),(R Z6450 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z7432,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z5088,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1736,(R Z5634 u106 106),Z1736,Z1736⟩,⟨(R Z2779 u38 38),Z6713,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3647,(R (R Z7696 u94 94) u122 122),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,(R Z4124 u84 84),Z194,Z194⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5222 u84 84),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2107,(R (R Z5806 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u127 Z3062 127),Z6930,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4600 u38 38) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1304,Z5339,Z1304,Z1304⟩,⟨Z2354,Z6079,Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R Z7120 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4850 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R (R Z5512 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6539,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3512,(R Z7567 u94 94),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z762 15),Z5117,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1814,Z5668,Z1814,Z1814⟩,⟨(R u63 Z2811 63),Z6742,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3716,Z7744,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R Z7817 u122 122),(R u65 Z30 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R Z5148 u38 38) u102 102),(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨(R u108 Z1864 108),(R (R Z5720 u38 38) u102 102),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u88 Z2889 88),(R Z6817 u122 122),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4236 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1181,(R Z5257 u84 84),Z1181,Z1181⟩,⟨(R Z2211 u44 44),(R Z5848 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3128 63),(R Z7000 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4724,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,(R (R Z5373 u38 38) u102 102),Z1392,Z1392⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6159 u52 52),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3292 127),(R Z7170 u52 52),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,Z4901,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5550,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2694,Z6595,Z2694,Z2694⟩,⟨Z3569,(R Z7634 u94 94),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3845,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z969 u81 81),(R Z5175 u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2001 u40 40),(R (R Z5756 u38 38) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),Z6840,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4384,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5990,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3195,(R Z7065 u52 52),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z499 76),(R Z4773 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1426 76),(R Z5402 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6310,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3327,(R Z7367 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z719,Z5073,Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5599 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R Z6692 u52 52),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R Z7682 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1057,(R Z5196 u84 84),Z1057,Z1057⟩,⟨(R u104 Z2074 104),(R (R Z5794 u38 38) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3018,(R Z6883 u122 122),Z3018,Z3018⟩⟩,⟨⟨(R Z374 u24 24),Z4492,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1285 u81 81),Z5313,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2339,Z6042,Z2339,Z2339⟩,⟨(R u63 Z3233 63),(R Z7104 u52 52),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4803,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1495 u94 94),(R (R Z5464 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6484 u52 52),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R (R Z7443 u94 94) u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),Z5103,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1762 u106 106),Z5648,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2790,Z6721,Z2790,Z2790⟩,⟨Z3661,(R (R Z7709 u52 52) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4140,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1108 82),(R (R Z5228 u84 84) u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2133 u106 106),(R (R Z5811 u38 38) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z6960 u94 94),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4616 u38 38) u102 102),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u82 Z1322 82),Z5348,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2361,(R Z6091 u52 52),Z2361,Z2361⟩,⟨(R u127 Z3259 127),(R Z7126 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4861 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,Z5522,Z1514,Z1514⟩,⟨(R u49 Z2609 49),Z6556,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3519,(R Z7579 u94 94),Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5125,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1822,(R (R Z5677 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u63 Z2826 63),(R Z6747 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,(R Z7758 u122 122),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3745,(R (R Z7767 u52 52) u122 122),(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z5131 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z1851 104),Z5702,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2847 127),Z6789,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4180,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R Z5237 u84 84),Z1129,Z1129⟩,⟨Z2143,(R (R Z5816 u38 38) u102 102),Z2143,Z2143⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6971 u94 94),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z420 1),Z4636,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1350,(R (R Z5354 u38 38) u102 102),Z1350,Z1350⟩,⟨Z2371,(R Z6099 u122 122),Z2371,Z2371⟩,⟨(R u63 Z3265 63),(R Z7134 u52 52),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4870 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,Z5532,Z1519,Z1519⟩,⟨(R u113 Z2624 113),Z6563,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,(R Z7594 u52 52),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3814,(R (R Z7850 u52 52) u122 122),(R u1 Z37 1)⟩,⟨Z922,(R (R Z5157 u38 38) u102 102),Z922,Z922⟩,⟨(R Z1896 u38 38),(R Z5734 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2898 88),Z6823,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z281,(R (R Z4279 u38 38) u102 102),Z281,Z281⟩,⟨(R u88 Z1217 88),(R Z5266 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 Z2219 108),Z5863,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),(R Z7024 u52 52),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4758,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1398,(R (R Z5382 u38 38) u102 102),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6242,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7329 u52 52),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z694,(R Z5059 u84 84),Z694,Z694⟩,⟨Z1619,(R (R Z5556 u38 38) u102 102),Z1619,Z1619⟩,⟨(R Z2699 u84 84),(R Z6618 u52 52),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3593,(R Z7641 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3858,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z996 u18 18) u24 24) u52 52),Z5183,(R (R (R Z996 u18 18) u24 24) u52 52),(R (R (R Z996 u18 18) u24 24) u52 52)⟩,⟨(R u104 Z2009 104),(R Z5770 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),(R Z6847 u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4424,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1257,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1257,Z1257⟩,⟨Z2300,Z6016,Z2300,Z2300⟩,⟨Z3200,Z7078,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R Z4780 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1439 76),Z5417,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2510 49),(R Z6347 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,(R Z7397 u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z726 15),Z5078,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5608 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,(R Z6702 u52 52),Z2755,Z2755⟩,⟨Z3635,(R Z7687 u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3881,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1074 u81 81),(R Z5204 u84 84),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R (R Z5799 u38 38) u102 102) u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u63 Z3036 63),Z6891,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z380,(R (R Z4520 u38 38) u102 102),Z380,Z380⟩,⟨Z1291,Z5329,Z1291,Z1291⟩,⟨Z2344,(R Z6058 u94 94),Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z7112,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4817 u38 38) u102 102),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1502,(R (R Z5475 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R Z6519 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z7458 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),(R Z5108 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1787,(R (R Z5654 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2801,Z6729,Z2801,Z2801⟩,⟨Z3683,(R (R Z7727 u52 52) u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R Z7786 u122 122),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5137,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z5708 u38 38) u102 102),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2859,Z6806,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),(R Z4200 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),(R Z5245 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,Z5824,Z2153,Z2153⟩,⟨(R u108 Z3114 108),(R Z6982 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4676,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,Z5362,Z1370,Z1370⟩,⟨Z2378,Z6131,Z2378,Z2378⟩,⟨(R u63 Z3269 63),(R Z7144 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R (R Z4875 u38 38) u102 102),Z669,Z669⟩,⟨Z1526,Z5537,Z1526,Z1526⟩,⟨(R u113 Z2635 113),Z6577,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R Z7611 u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z940,(R (R Z5161 u38 38) u102 102),Z940,Z940⟩,⟨(R Z1918 u102 102),Z5747,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6828 u122 122),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z294,Z4323,Z294,Z294⟩,⟨(R u88 Z1224 88),(R Z5271 u84 84),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2241,Z5869,Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z7033 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z484,Z4763,Z484,Z484⟩,⟨Z1405,(R (R Z5387 u38 38) u102 102),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6255,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z7344 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z702,(R Z5063 u84 84),Z702,Z702⟩,⟨(R Z1630 u24 24),(R Z5568 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),Z6659,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,(R Z7649 u52 52),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,Z5188,Z1027,Z1027⟩,⟨(R u104 Z2061 104),Z5784,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2979,(R Z6862 u122 122),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z343 79),Z4452,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1264,(R Z5299 u84 84),Z1264,Z1264⟩,⟨Z2326,Z6023,Z2326,Z2326⟩,⟨(R Z3224 u122 122),Z7095,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4789,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1470,Z5431,Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R Z6438 u52 52),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R Z7422 u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z5084,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1733 u38 38),(R (R Z5621 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2776 u38 38),(R (R Z6707 u52 52) u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3642,(R Z7693 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3980,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1085,(R Z5210 u84 84),Z1085,Z1085⟩,⟨Z2083,(R (R Z5803 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z6899,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z390,Z4588,Z390,Z390⟩,⟨Z1298,(R Z5333 u106 106),Z1298,Z1298⟩,⟨Z2349,Z6067,Z2349,Z2349⟩,⟨(R u127 Z3251 127),(R Z7117 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4838,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1507,(R (R Z5480 u38 38) u102 102),Z1507,Z1507⟩,⟨(R u113 Z2570 113),(R (R Z6531 u94 94) u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3498,(R Z7486 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),Z5114,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,Z5662,Z1809,Z1809⟩,⟨(R Z2805 u102 102),(R Z6737 u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3701,(R (R Z7732 u94 94) u122 122),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R (R Z7795 u52 52) u122 122),(R u65 Z25 65)⟩,⟨(R u82 Z908 82),Z5144,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5717 u38 38) u102 102),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),Z6814,(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z258,(R (R (R Z4220 u38 38) u84 84) u102 102),Z258,Z258⟩,⟨(R u88 Z1159 88),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2159 u44 44),(R Z5843 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3119 u122 122),(R (R Z6991 u94 94) u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4708,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z5369,Z1388,Z1388⟩,⟨(R (R Z2396 u102 102) u106 106),Z6155,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3273 63),(R Z7162 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z682,Z4898,Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5544 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2681,(R Z6590 u52 52),Z2681,Z2681⟩,⟨Z3561,(R (R Z7631 u52 52) u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5172 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1923,(R (R Z5753 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R (R Z6836 u52 52) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4360,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5276 u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5915,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3182,(R Z7057 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z491,(R Z4768 u84 84),Z491,Z491⟩,⟨Z1421,Z5393,Z1421,Z1421⟩,⟨(R Z2477 u44 44),Z6286,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3323,Z7358,Z3323,Z3323⟩⟩,⟨⟨Z712,(R Z5069 u84 84),Z712,Z712⟩,⟨(R u88 Z1652 88),Z5596,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2733 113),Z6667,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3615,Z7674,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,Z5192,Z1048,Z1048⟩,⟨(R u104 Z2065 104),(R (R Z5790 u38 38) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2987,(R Z6880 u122 122),Z2987,Z2987⟩⟩,⟨⟨Z353,Z4476,Z353,Z353⟩,⟨Z1273,(R Z5309 u84 84),Z1273,Z1273⟩,⟨Z2330,Z6031,Z2330,Z2330⟩,⟨(R (R Z3228 u94 94) u122 122),Z7099,(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4795,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1492,Z5453,Z1492,Z1492⟩,⟨(R u113 Z2530 113),Z6454,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R Z7433 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),Z5090,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R Z5635 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2781,Z6716,Z2781,Z2781⟩,⟨Z3651,(R (R Z7702 u52 52) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4128,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z5224 u84 84),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z2108,(R (R Z5807 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u127 Z3063 127),Z6934,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4604 u38 38) u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1307,Z5341,Z1307,Z1307⟩,⟨Z2355,Z6087,Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R Z7122 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4855,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1511,(R Z5514 u106 106),Z1511,Z1511⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6546,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3514,(R Z7575 u52 52),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5118 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,Z5671,Z1815,Z1815⟩,⟨(R u63 Z2814 63),Z6744,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3718,(R Z7745 u52 52),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R Z7837 u52 52),(R u65 Z32 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z5150 u106 106),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z1871,(R (R Z5721 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u104 Z2891 104),(R Z6818 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4240 u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u88 Z1210 88),(R Z5258 u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2212 u44 44),(R Z5851 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),(R Z7006 u52 52),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z459,(R Z4751 u84 84),Z459,Z459⟩,⟨Z1393,(R Z5375 u106 106),Z1393,Z1393⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6160 u52 52),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3293 127),(R (R Z7171 u52 52) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z690,Z4902,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5552 u38 38) u102 102) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2695 u84 84),(R Z6599 u122 122),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3572,(R Z7635 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z978,(R Z5176 u106 106),Z978,Z978⟩,⟨(R Z2002 u40 40),(R (R Z5757 u38 38) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z6842,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4388 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1236,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1236,Z1236⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5991,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3196,(R Z7067 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R Z510 u106 106),(R Z4774 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u76 Z1430 76),Z5408,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u104 Z2494 104),Z6311,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3351,(R Z7387 u122 122),Z3351,Z3351⟩⟩,⟨⟨(R Z720 u94 94),Z5074,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),Z6695,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3619,Z7683,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,⟨Z1063,(R Z5197 u84 84),Z1063,Z1063⟩,⟨(R u104 Z2075 104),(R (R Z5795 u38 38) u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3019 63),Z6886,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4500,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1286 u81 81),(R Z5320 u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2340,Z6043,Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R Z7106 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4804 u38 38) u102 102),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1496 u94 94),(R Z5466 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),(R Z6494 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,Z7445,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),Z5104,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5649,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2792,Z6723,Z2792,Z2792⟩,⟨Z3663,(R (R Z7711 u94 94) u122 122),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4152,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R Z5231 u84 84),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R Z2134 u106 106),(R (R Z5812 u38 38) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3093 u52 52),Z6961,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z406,(R (R Z4620 u38 38) u102 102),Z406,Z406⟩,⟨(R u82 Z1328 82),Z5350,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2364,(R Z6092 u52 52),Z2364,Z2364⟩,⟨(R u127 Z3260 127),(R (R Z7127 u94 94) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4862,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,(R (R Z5523 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u49 Z2610 49),(R Z6558 u52 52),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R (R Z7585 u52 52) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z786 79),Z5126,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R Z5678 u38 38) u102 102),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u127 Z2834 127),(R Z6768 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3735,(R Z7763 u52 52),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3746,(R Z7768 u122 122),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z5134,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u108 Z1852 108),Z5704,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z2850 127),(R Z6790 u52 52),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4189 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1141,Z1141⟩,⟨Z2144,(R Z5818 u106 106),Z2144,Z2144⟩,⟨(R u108 Z3105 108),Z6978,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z423 1),Z4640,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1364,(R Z5356 u106 106),Z1364,Z1364⟩,⟨(R Z2372 u38 38),Z6106,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3266 63),(R Z7136 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4871 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R (R Z5533 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2632 113),(R Z6566 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,(R Z7596 u122 122),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R Z7851 u122 122),(R u1 Z39 1)⟩,⟨Z935,(R (R (R Z5158 u38 38) u102 102) u106 106),Z935,Z935⟩,⟨Z1897,(R Z5735 u106 106),Z1897,Z1897⟩,⟨(R u88 Z2900 88),Z6825,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z284,(R (R Z4280 u38 38) u102 102),Z284,Z284⟩,⟨(R u88 Z1218 88),(R Z5267 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2223 108),Z5864,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),(R Z7026 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4759 u38 38) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1399,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6246,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7331 u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z695,(R Z5060 u84 84),Z695,Z695⟩,⟨(R Z1627 u24 24),(R (R Z5557 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,(R Z6620 u52 52),Z2700,Z2700⟩,⟨Z3595,(R (R Z7642 u94 94) u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z5185,Z1023,Z1023⟩,⟨(R u104 Z2010 104),(R Z5772 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2968,Z6859,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z335 79),Z4432,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1259,(R (R Z5294 u84 84) u106 106),Z1259,Z1259⟩,⟨Z2303,(R Z6018 u52 52),Z2303,Z2303⟩,⟨Z3201,(R Z7079 u52 52),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4783 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1442 u84 84),Z5421,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2515 49),Z6410,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3375,(R Z7412 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5079 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5615,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2764,(R Z6703 u52 52),Z2764,Z2764⟩,⟨Z3637,(R Z7688 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z164,Z3885,Z164,Z164⟩,⟨(R Z1075 u81 81),(R Z5206 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R (R Z5800 u38 38) u102 102) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z3037 63),Z6893,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4556 u38 38) u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1292,Z5330,Z1292,Z1292⟩,⟨Z2345,(R Z6059 u94 94),Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7114,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4819 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1503,(R (R Z5477 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R (R Z6521 u52 52) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,Z7459,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z752 79),Z5109,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1788,(R Z5656 u106 106),Z1788,Z1788⟩,⟨(R Z2802 u102 102),(R Z6730 u122 122),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3684,(R (R Z7729 u94 94) u122 122),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R Z7791 u52 52),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5138,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1857 104),(R Z5710 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6807 u94 94),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨Z244,(R Z4204 u84 84),Z244,Z244⟩,⟨(R Z1154 u24 24),(R Z5246 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,Z5834,Z2154,Z2154⟩,⟨Z3115,(R Z6983 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z440 65),Z4680,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,Z5363,Z1371,Z1371⟩,⟨Z2384,Z6135,Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R Z7149 u52 52),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,Z4882,Z671,Z671⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z6579,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,(R Z7622 u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,(R (R Z5162 u38 38) u102 102),Z960,Z960⟩,⟨(R Z1919 u102 102),Z5748,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6829 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4336 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1228 88),(R Z5273 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2273 108),Z5870,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3166 127),(R Z7034 u52 52),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4764,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1407,(R (R Z5388 u38 38) u102 102),Z1407,Z1407⟩,⟨Z2454,Z6279,Z2454,Z2454⟩,⟨Z3318,(R (R Z7350 u52 52) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z704,(R (R (R Z5064 u38 38) u84 84) u102 102),Z704,Z704⟩,⟨(R Z1631 u24 24),(R Z5571 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),Z6660,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3604,(R Z7651 u122 122),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z5189,Z1038,Z1038⟩,⟨(R u104 Z2062 104),Z5785,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2981,Z6870,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z344 79),Z4456,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1265,(R Z5302 u84 84),Z1265,Z1265⟩,⟨Z2327,(R Z6026 u122 122),Z2327,Z2327⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z7096 u94 94),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4790 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,Z5442,Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R Z6440 u52 52),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7423 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),Z5086,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1734 u38 38),(R (R Z5623 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2777 u38 38),(R (R Z6708 u52 52) u122 122),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3644,(R (R Z7694 u52 52) u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z3984 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1086,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1086,Z1086⟩,⟨Z2084,(R (R Z5804 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u127 Z3051 127),(R Z6900 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4592 u38 38) u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1300,Z5334,Z1300,Z1300⟩,⟨Z2351,Z6071,Z2351,Z2351⟩,⟨(R u127 Z3252 127),(R Z7118 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4840 u38 38) u102 102),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1508,Z5510,Z1508,Z1508⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6535,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3500,(R (R Z7487 u52 52) u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z760 15),Z5115,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,(R (R Z5663 u38 38) u102 102),Z1812,Z1812⟩,⟨Z2806,Z6738,Z2806,Z2806⟩,⟨Z3703,Z7733,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R Z7796 u122 122),(R u65 Z27 65)⟩,⟨(R u82 Z910 82),Z5146,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R (R Z5718 u38 38) u102 102) u106 106),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R Z6815 u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩⟩,⟨⟨Z261,(R Z4224 u84 84),Z261,Z261⟩,⟨(R u88 Z1161 88),(R Z5254 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R Z5846 u106 106),Z2189,Z2189⟩,⟨Z3124,Z6995,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),Z4712,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,Z5371,Z1389,Z1389⟩,⟨(R Z2397 u106 106),Z6156,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3274 63),(R Z7167 u52 52),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z685,Z4899,Z685,Z685⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5547,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2684,(R Z6591 u52 52),Z2684,Z2684⟩,⟨Z3566,(R Z7632 u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3832,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5173 u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1977,(R (R (R Z5754 u38 38) u102 102) u106 106),Z1977,Z1977⟩,⟨(R u49 Z2927 49),(R Z6837 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4372,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5955,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3188,Z7058,Z3188,Z3188⟩⟩,⟨⟨(R u76 Z496 76),(R Z4771 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1423 76),(R Z5399 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2478 u40 40),Z6287,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,(R Z7359 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z715,(R Z5071 u84 84),Z715,Z715⟩,⟨(R Z1655 u94 94),Z5597,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2738 113),(R Z6690 u52 52),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3616,(R Z7675 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1051,(R Z5194 u84 84),Z1051,Z1051⟩,⟨(R u104 Z2066 104),(R (R Z5791 u38 38) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2989,(R Z6881 u52 52),Z2989,Z2989⟩⟩,⟨⟨Z354,(R (R Z4480 u38 38) u102 102),Z354,Z354⟩,⟨(R Z1282 u81 81),(R Z5310 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2331,Z6038,Z2331,Z2331⟩,⟨(R (R Z3229 u94 94) u122 122),Z7101,(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4797,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1493,(R (R Z5455 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z6470,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z7434 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5093 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5636 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2783,Z6719,Z2783,Z2783⟩,⟨Z3654,(R Z7703 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4132,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1105 88),(R Z5225 u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2130 u106 106),(R (R Z5809 u38 38) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,(R Z6943 u52 52),Z3068,Z3068⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4608 u38 38) u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1314 u18 18),(R (R Z5343 u38 38) u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2358,Z6088,Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z7124 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4858,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1512,Z5520,Z1512,Z1512⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,⟨Z3515,(R Z7577 u122 122),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z767 15),(R Z5120 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R Z6745 u52 52),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3719,Z7755,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3774,(R Z7839 u122 122),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5153,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z1892 u38 38),(R (R Z5722 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2892 88),Z6819,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4244 u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1211 88),(R (R (R Z5259 u38 38) u84 84) u102 102),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2214 u44 44),(R Z5852 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),(R Z7008 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z465,Z4754,Z465,Z465⟩,⟨Z1394,Z5378,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6163,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7172 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z691,Z4903,Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5553 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2696 u84 84),Z6607,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3575,(R Z7637 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3848,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5177 u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 Z2004 104),(R (R Z5758 u38 38) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),Z6844,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4400,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1251,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1251,Z1251⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5999,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3197,Z7070,Z3197,Z3197⟩⟩,⟨⟨Z512,(R (R (R Z4775 u38 38) u84 84) u102 102),Z512,Z512⟩,⟨(R u76 Z1432 76),Z5411,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6336,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3352,(R Z7392 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R Z721 u94 94),Z5075,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5604,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z6696,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3620,(R Z7684 u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,⟨(R Z1070 u81 81),(R Z5198 u84 84),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 Z2076 104),(R (R (R Z5796 u38 38) u102 102) u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z3023 63),Z6888,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4512,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1287 u81 81),Z5323,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2341,Z6050,Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R Z7107 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4812,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R Z1497 u94 94),Z5471,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6495 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,Z7449,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),Z5105,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5651,Z1765,Z1765⟩,⟨Z2794,Z6725,Z2794,Z2794⟩,⟨Z3665,(R Z7719 u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4156 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z5234 u84 84),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨Z2135,(R (R Z5813 u38 38) u102 102),Z2135,Z2135⟩,⟨(R Z3094 u44 44),(R Z6968 u52 52),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4624 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5351,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2367,Z6094,Z2367,Z2367⟩,⟨(R u127 Z3261 127),Z7129,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4864,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R Z5525 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2621 113),(R Z6559 u52 52),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3522,(R Z7586 u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z787 79),Z5127,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1845 104),(R (R Z5679 u38 38) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2837 127),(R Z6776 u52 52),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3737,Z7764,Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28994 ok28994)
