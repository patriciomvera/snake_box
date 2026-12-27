import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s36093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 8707908158857985982556) (lf 57349)) (node (lf 1564815) (lf 954858784151683107) (lf 1564815) (lf 1564815)) (node (lf 14832672909) (lf 8043735265026314502172) (lf 14832672909) (lf 14832672909)) (node (lf 16980484325) (lf 15571083368) (lf 16980484325) (lf 16980484325))) (node (node (lf 22541666230281) (lf 3178857) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438613270539) (lf 963883583041880142) (lf 32438613270539) (lf 32438613270539)) (node (lf 12544200348022960848916) (lf 9150404810258172526636) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724936103172250681428) (lf 129751499767816) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301723147) (lf 774708755769425936) (lf 5301723147) (lf 5301723147)) (node (lf 1499289) (lf 9297915697060171284496) (lf 1499289) (lf 1499289)) (node (lf 121510733455517) (lf 7822347334334842257472) (lf 121510733455517) (lf 121510733455517)) (node (lf 14020102025499227553884) (lf 11140382756) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429642887) (lf 963877533110681628) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 9297915701458217795608) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1004410478438940684) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 15838576690) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 10805780625) (lf 837769597188259894) (lf 10805780625) (lf 10805780625)) (node (lf 12322920481182758518798) (lf 8043555127638289121320) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16175194343) (lf 1004418178778546244) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 1080980466318344259) (lf 1417261) (lf 1417261)) (node (lf 9076798001593970114710) (lf 9298086849239174463532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 1044912086343516172) (lf 16577880279) (lf 16577880279))) (node (node (lf 44531361898505) (lf 981874338628845584) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711491737) (lf 8043564121643404345360) (lf 16711491737) (lf 16711491737)) (node (lf 843877) (lf 8043735292514105196622) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 950308) (lf 2105595) (lf 2105595))) (node (node (lf 1946378259) (lf 837761900606865448) (lf 1946378259) (lf 1946378259)) (node (lf 1613957) (lf 8855301930079440338968) (lf 1613957) (lf 1613957)) (node (lf 16175145191) (lf 1564708) (lf 16175145191) (lf 16175145191)) (node (lf 3490073) (lf 13556645962) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 927848738104918074) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47834460741651) (lf 8043645199630836695080) (lf 47834460741651) (lf 47834460741651)) (node (lf 111225898279995991999184976) (lf 122609640308818) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 1135039060579942512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 67626072694859) (lf 8855274920576303972398) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130793) (lf 9396191244) (lf 16712130793) (lf 16712130793))) (node (node (lf 1812111379) (lf 878301993096364056) (lf 1812111379) (lf 1812111379)) (node (lf 1532077) (lf 8855301925681393827856) (lf 1532077) (lf 1532077)) (node (lf 1990891) (lf 9298239996915272777818) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 107763280150566) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 13356277897) (lf 7822176177757792567324) (lf 13356277897) (lf 13356277897)) (node (lf 7181262891) (lf 1004413778718703654) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 14764900444) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 954870336271843392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 8855419032465845207080) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 990866690986508296) (lf 7852679219) (lf 7852679219))) (node (node (lf 11610988683) (lf 107214866432035) (lf 11610988683) (lf 11610988683)) (node (lf 11289668611578869858322) (lf 7822122127965194256400) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9224371956933029675162) (lf 8855419035764380090414) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 14093533204) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046451145187332) (lf 774704900767768604) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1135012671697289372) (lf 9150666003643397701648) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 6778560549) (lf 891817738707189768) (lf 6778560549) (lf 6778560549)) (node (lf 1157563659344281792) (lf 108863060230186) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 221207) (lf 1080958476085461027) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 6862972507520915324956) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 1826866) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457327) (lf 990899677946413124) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548869) (lf 3408193) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 963865988708352046) (lf 2214830105) (lf 2214830105)) (node (lf 120959836651660) (lf 8855401011470265925660) (lf 120959836651660) (lf 120959836651660)) (node (lf 1957999) (lf 1826932) (lf 1957999) (lf 1957999))) (node (node (lf 9740061028098951421956) (lf 3342697) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884478223274941366282) (lf 1080977173353726030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832804037) (lf 9150422824656682041388) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 945830694042075144) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 819744752043212816) (lf 9731956875) (lf 9731956875)) (node (lf 12282306713) (lf 7084324422609508073488) (lf 12282306713) (lf 12282306713)) (node (lf 16980353237) (lf 9298086860234290741312) (lf 16980353237) (lf 16980353237)) (node (lf 16980599005) (lf 11408850980) (lf 16980599005) (lf 16980599005))) (node (node (lf 13745439023113) (lf 1080971123422527516) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 7822194189957278826520) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 105012756348940) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 13153992772) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 927848737836482614) (lf 303139) (lf 303139)) (node (lf 1071978770998051014) (lf 7822203205952626606120) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 122608835002438) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885902347) (lf 3309941) (lf 2885902347) (lf 2885902347)) (node (lf 59926403915789) (lf 981902377450422358) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761433) (lf 9150539918246993887276) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 93467883945996) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035389081661512728588) (lf 1116982327450206224) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 67623924949035) (lf 6863008529720864587792) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 9298140911126400680014) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 1062957271447273508) (lf 2105535) (lf 2105535))) (node (node (lf 3959644171) (lf 954855490918711336) (lf 3959644171) (lf 3959644171)) (node (lf 56630687948871) (lf 8043735262827291246616) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241449) (lf 122608834625572) (lf 15638241449) (lf 15638241449)) (node (lf 3473693) (lf 13556940874) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 9463472261) (lf 9463472261)) (node (lf 30239321546759) (lf 963877535123947578) (lf 30239321546759) (lf 30239321546759)) (node (lf 63227757748243) (lf 7822347321140702724136) (lf 63227757748243) (lf 63227757748243)) (node (lf 132507192107241) (lf 630578717038575624) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (node (lf 91277957943849737030778894) (lf 6346364587667236257808) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12765696388745191374874) (lf 8855301942174068244526) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2040041) (lf 115454224138260) (lf 2040041) (lf 2040041))) (node (node (lf 5570453523) (lf 878307490654584856) (lf 5570453523) (lf 5570453523)) (node (lf 16980074669) (lf 7896134284241535614992) (lf 16980074669) (lf 16980074669)) (node (lf 1990819) (lf 860264503768612872) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 115459861659686) (lf 8658034801) (lf 8658034801))) (node (node (lf 10477894764999764770828) (lf 837764099630121004) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1908933) (lf 9297915703657241051164) (lf 1908933) (lf 1908933)) (node (lf 15906726059) (lf 1044957720237375526) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 115454224498738) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 981891934036115520) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 9298239969427482083368) (lf 1744981) (lf 1744981)) (node (lf 8255332403) (lf 7453232278088559411208) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537279629) (lf 116561319460899) (lf 10537279629) (lf 10537279629)) (node (lf 1499191) (lf 9150287701274697891856) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 7822257256844736544822) (lf 6241869909) (lf 6241869909)) (node (lf 16846250171) (lf 950292) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 783715955829489692) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 7084252369413516525592) (lf 516143) (lf 516143)) (node (lf 129757943210180) (lf 122604673957896) (lf 129757943210180) (lf 129757943210180)) (node (lf 3227907) (lf 120957688315946) (lf 3227907) (lf 3227907))) (node (node (lf 10551816850932691550222) (lf 1116999921515298860) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15772278987) (lf 9297942725255005323292) (lf 15772278987) (lf 15772278987)) (node (lf 13429788193594314407980) (lf 13289119814) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3277107) (lf 945864778902536262) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 2214797329) (lf 1080959575597105187) (lf 2214797329) (lf 2214797329)) (node (lf 129757137633420) (lf 9298239962830412316700) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584210991) (lf 129757338239026) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731907717) (lf 3309933) (lf 9731907717) (lf 9731907717)) (node (lf 102816082649227) (lf 1135020368882270286) (lf 102816082649227) (lf 102816082649227)) (node (lf 1540278906820018198) (lf 8043645201829859950636) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8121147447) (lf 8707854069482969071624) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 11745222795) (lf 11745222795)) (node (lf 1581209) (lf 8043555114444149587984) (lf 1581209) (lf 1581209)) (node (lf 1827035) (lf 9150539929242110165056) (lf 1827035) (lf 1827035)) (node (lf 1153060609606910172) (lf 13153894436) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1261025489527685140) (lf 774711497837576227) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1613893) (lf 7084333434206809341976) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 122604942688268) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 129755526299716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 981884785264377910) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 9297942731852075089960) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 122609103437898) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 1351139264859242508) (lf 1135024766928781398) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 16711852185) (lf 9298140892434703007788) (lf 16711852185) (lf 16711852185)) (node (lf 70926621122665) (lf 107761535320076) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 720655664502898824) (lf 734172511369134104) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550758555) (lf 9297978747454954586128) (lf 12550758555) (lf 12550758555)) (node (lf 1925349) (lf 9298122900026426048596) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 115456506216484) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 981877088682983464) (lf 12550643867) (lf 12550643867)) (node (lf 14430101703) (lf 8855419023669752184856) (lf 14430101703) (lf 14430101703)) (node (lf 16712016041) (lf 129757338239012) (lf 16712016041) (lf 16712016041)) (node (lf 3408159) (lf 15838576720) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1116999922454822970) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605361361107) (lf 9150512894450206359592) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507124990184) (lf 74769206771720) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 8855121781696298680336) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733439131) (lf 8855364992568851546158) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615675) (lf 882796790993436692) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496403) (lf 963859940656201752) (lf 15944596496403) (lf 15944596496403)) (node (lf 2072769) (lf 8043735258429244735504) (lf 2072769) (lf 2072769)) (node (lf 7852597349) (lf 1004393985495842824) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 11141021734) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361549) (lf 864785690951942188) (lf 10537361549) (lf 10537361549)) (node (lf 127556637982856) (lf 7084324429206577840156) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250155) (lf 14966669354) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 8707773037675025088580) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (node (lf 11342766217) (lf 1116999922857476160) (lf 11342766217) (lf 11342766217)) (node (lf 64327135158341) (lf 7822203208151649861676) (lf 64327135158341) (lf 64327135158341)) (node (lf 137455464243410) (lf 7231889363602151653384) (lf 137455464243410) (lf 137455464243410))) (node (node (lf 11611119757) (lf 136352529055779) (lf 11611119757) (lf 11611119757)) (node (lf 65424633159703) (lf 6715371526736136437776) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398294557) (lf 7896134305132256542774) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084845) (lf 107759924707348) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838659591) (lf 837759151358033948) (lf 5838659591) (lf 5838659591)) (node (lf 1564847) (lf 9297861658262689251352) (lf 1564847) (lf 1564847)) (node (lf 7047274567) (lf 122604674252808) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 8117450191423830261802) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 878301994572759086) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 7822284264148849655836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 655423) (lf 16175177963) (lf 16175177963)) (node (lf 3424567) (lf 945866977925791818) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 1204357) (lf 1204357)) (node (lf 270353) (lf 1116988376039227438) (lf 270353) (lf 270353)) (node (lf 61028331806791) (lf 7084324435803647606824) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449927727) (lf 909834889686761540) (lf 7449927727) (lf 7449927727))) (node (node (lf 11342651529) (lf 3375473) (lf 11342651529) (lf 11342651529)) (node (lf 8633913991695816810658) (lf 981901277938794580) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16577650899) (lf 7822347323339725979692) (lf 16577650899) (lf 16577650899)) (node (lf 7986667575) (lf 747674506507878412) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 13892968591) (lf 13892968591)) (node (lf 2039961) (lf 6862972500923845558288) (lf 2039961) (lf 2039961)) (node (lf 193520221159456) (lf 9298140903429819285568) (lf 193520221159456) (lf 193520221159456)) (node (lf 1007735) (lf 14093533220) (lf 1007735) (lf 1007735))) (node (node (lf 1253527) (lf 783718705078321192) (lf 1253527) (lf 1253527)) (node (lf 11953940565910645915652) (lf 7822239225953552613400) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 14965932052) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326229) (lf 120959567364166) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 1135014320695902262) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7583965201) (lf 8855274917277769089064) (lf 7583965201) (lf 7583965201)) (node (lf 62129856913489) (lf 12818743376) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 15906218125) (lf 1135026963804553306) (lf 15906218125) (lf 15906218125)) (node (lf 51133398278219) (lf 7822239238048180518958) (lf 51133398278219) (lf 51133398278219)) (node (lf 1693419988264583272) (lf 115458116829196) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 87970662170760) (lf 774708756306296856) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581243) (lf 7600923328666862616592) (lf 1581243) (lf 1581243)) (node (lf 1925351) (lf 9150666041026793046100) (lf 1925351) (lf 1925351)) (node (lf 1958111) (lf 127551134302244) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 1080956277062393896) (lf 12550627467) (lf 12550627467)) (node (lf 14430036103) (lf 6346436651858344083484) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 12819152934) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 129756465823826) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 927848738507571264) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953375891) (lf 9150539916047970631720) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 74774575480840) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 89620667195420) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 6420169578360718196752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 8855392014166615818286) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 13153894420) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182728842672787832836) (lf 1134996726496591896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1417373) (lf 8043744265628499492880) (lf 1417373) (lf 1417373)) (node (lf 7315693637) (lf 14966390792) (lf 7315693637) (lf 7315693637)) (node (lf 17249050817) (lf 945847188998209574) (lf 17249050817) (lf 17249050817))) (node (node (lf 14832345229) (lf 954857689941966892) (lf 14832345229) (lf 14832345229)) (node (lf 58829174300683) (lf 8043555121041219354652) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727060930667) (lf 1004418177033715754) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457325) (lf 1062957271447371844) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13745036271623) (lf 3195235) (lf 13745036271623) (lf 13745036271623)) (node (lf 127554691580040) (lf 954876381639639118) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995510293) (lf 7084369473998944649260) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867109) (lf 111059801817096) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973575) (lf 734172510832263184) (lf 1140973575) (lf 1140973575)) (node (lf 16577388711) (lf 7822176171160722800656) (lf 16577388711) (lf 16577388711)) (node (lf 8389369885) (lf 8043735281518988918842) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366109) (lf 7785283604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429659287) (lf 927831143905607708) (lf 14429659287) (lf 14429659287)) (node (lf 1441222253865320480) (lf 7600815246673852039192) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040927463) (lf 9395757068) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 13556596786) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 864786790463569966) (lf 1564827) (lf 1564827)) (node (lf 15906611403) (lf 7822347314543632957468) (lf 15906611403) (lf 15906611403)) (node (lf 16175177957) (lf 14764703807) (lf 16175177957) (lf 16175177957)) (node (lf 3359035) (lf 1062964968028782672) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 1826959) (lf 954858789453594670) (lf 1826959) (lf 1826959)) (node (lf 15906414733) (lf 8855392004271011168284) (lf 15906414733) (lf 15906414733)) (node (lf 15906676909) (lf 15839256684) (lf 15906676909) (lf 15906676909))) (node (node (lf 9739988966106397196292) (lf 3211625) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 981897979403911246) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308438262509879316) (lf 9297978762848117375020) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724918087124272316500) (lf 9127755784) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154239495) (lf 878296495001272336) (lf 3154239495) (lf 3154239495)) (node (lf 2039991) (lf 6420241635954756255760) (lf 2039991) (lf 2039991)) (node (lf 16980353243) (lf 8043708263219759530048) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025498824900700) (lf 891803990382395428) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429905047) (lf 981874339434151964) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 6420241640352802766872) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 891817738975625228) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 950322) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 878304194132918326) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717255) (lf 8855211866882985787432) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 1062972120760156228) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 3539313) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 1080980471888609364) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761493) (lf 7896161321232462676012) (lf 1761493) (lf 1761493)) (node (lf 16577880247) (lf 6272640659568023879692) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361882121) (lf 981891930814890000) (lf 44531361882121) (lf 44531361882121)) (node (lf 1116998272919339160) (lf 8855220860888101011472) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 876645) (lf 8855392031758801862734) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 945863679390810148) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 864783498371137576) (lf 3959660571) (lf 3959660571)) (node (lf 15369674949) (lf 9298023787849274884120) (lf 15369674949) (lf 15369674949)) (node (lf 15638257833) (lf 1826852) (lf 15638257833) (lf 15638257833)) (node (lf 3522841) (lf 120959835799626) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 954865386523361338) (lf 1368103) (lf 1368103)) (node (lf 63228026200147) (lf 8855301938875533361192) (lf 63228026200147) (lf 63228026200147)) (node (lf 13577380161132323242088) (lf 122610311397468) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852390) (lf 1135043456478969976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 67626072694811) (lf 9297996778346138517550) (lf 67626072694811) (lf 67626072694811)) (node (lf 2040055) (lf 8560172032700990390284) (lf 2040055) (lf 2040055))) (node (node (lf 3422724115) (lf 837759151089598488) (lf 3422724115) (lf 3422724115)) (node (lf 1532061) (lf 9150449830861283524624) (lf 1532061) (lf 1532061)) (node (lf 1925315) (lf 9298276037806919712880) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 108862791794726) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944730714125) (lf 783720904101576748) (lf 15944730714125) (lf 15944730714125)) (node (lf 1908935) (lf 8043537106642709839900) (lf 1908935) (lf 1908935)) (node (lf 16040960235) (lf 122606687223846) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 129757942218856) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 963875884313002048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 9150566937645734903848) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896979) (lf 91268592222216) (lf 7986896979) (lf 7986896979))) (node (node (lf 86321394720901) (lf 102265520676922) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289920815357227327522) (lf 7895909104260166680592) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9224371956933029609626) (lf 9298140893534214635566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 14764703764) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 774708756574732316) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 9298239956233342550032) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 909832137216704520) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 111062083518506) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 1080958479508570156) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 7084333436405832597532) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68726792429613) (lf 13153894463) (lf 68726792429613) (lf 68726792429613)) (node (lf 3506479) (lf 8707908145663846449220) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 90119) (lf 90119)) (node (lf 2214830097) (lf 963877534318641198) (lf 2214830097) (lf 2214830097)) (node (lf 129755929673868) (lf 8855419025868775440412) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211051) (lf 14965932082) (lf 7584211051) (lf 7584211051))) (node (node (lf 92918464454791) (lf 3178861) (lf 92918464454791) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 1117005968225271886) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120960574963908) (lf 7600923344060025405484) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121147507) (lf 1044909887320621064) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956871) (lf 878301992559493136) (lf 9731956871) (lf 9731956871)) (node (lf 16711606441) (lf 7600833256674315042832) (lf 16711606441) (lf 16711606441)) (node (lf 14832803997) (lf 7896161332227578953792) (lf 14832803997) (lf 14832803997)) (node (lf 17249050861) (lf 909820588183601188) (lf 17249050861) (lf 17249050861))) (node (node (lf 18143619751945) (lf 1116999920441557020) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630403) (lf 8855211858086892765208) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 122604942393356) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 115461874925636) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 954863187500105782) (lf 319523) (lf 319523)) (node (lf 999912930287337614) (lf 8043564134837543878696) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 111063492853834) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033385995) (lf 3252619) (lf 5033385995) (lf 5033385995)) (node (lf 1351104630041640972) (lf 981902379597906006) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16711868569) (lf 9298113870836938735660) (lf 16711868569) (lf 16711868569)) (node (lf 9150697582724241866934) (lf 765688905822715916) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035389081661512728584) (lf 1116999919636250640) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11585104751532957909034) (lf 7084369458605781860368) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942187) (lf 9150666037728258162766) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 107759924707364) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 954870334661230632) (lf 6107389979) (lf 6107389979)) (node (lf 47834057990151) (lf 8855392002071987912728) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712081641) (lf 122609103093796) (lf 16712081641) (lf 16712081641)) (node (lf 3490077) (lf 14093533264) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 981886984287633466) (lf 56628540153895) (lf 56628540153895)) (node (lf 102158438002440724053245970) (lf 7896134297435675148328) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 6124949611188743929864) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 24740152582149) (lf 3408255) (lf 24740152582149) (lf 24740152582149)) (node (lf 96218744414351) (lf 7084234350616960499728) (lf 96218744414351) (lf 96218744414351)) (node (lf 12765696388745191309338) (lf 9150449847353957941294) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056315) (lf 120952453365780) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 927848735823216664) (lf 14161207443) (lf 14161207443)) (node (lf 16980074653) (lf 8855364976076177129488) (lf 16980074653) (lf 16980074653)) (node (lf 8929278100447367282850) (lf 1004379691844468744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056889) (lf 120957419880486) (lf 1056889) (lf 1056889))) (node (node (lf 85837127537679366701088780) (lf 878304193461829676) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613961) (lf 6420241642551826022428) (lf 1613961) (lf 1613961)) (node (lf 16040943819) (lf 1062972118746890278) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 891820483728162884) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 1080969474624847936) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 9298275998224501112872) (lf 51132995625029) (lf 51132995625029)) (node (lf 7718199347) (lf 747672310303211528) (lf 7718199347) (lf 7718199347))) (node (node (lf 11611021453) (lf 117660831105059) (lf 11611021453) (lf 11611021453)) (node (lf 30239992635415) (lf 9297861653864642740240) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369947) (lf 7822284278442500816950) (lf 8389369947) (lf 8389369947)) (node (lf 16846119099) (lf 107757508788244) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 878297595318222876) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 7822122132363240767512) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 1004423672310235144) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 127554758180906) (lf 3260675) (lf 3260675))) (node (node (lf 1319067) (lf 1135001675037114412) (lf 1319067) (lf 1319067)) (node (lf 13893197963) (lf 7084369465202851627036) (lf 13893197963) (lf 13893197963)) (node (lf 13429788191944845590572) (lf 14966898758) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3309875) (lf 108859436433478) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 1080959579020197934) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 6420241649148895789096) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 14966226994) (lf 7449960527) (lf 7449960527))) (node (node (lf 11342520453) (lf 3342701) (lf 11342520453) (lf 11342520453)) (node (lf 129205167055019) (lf 963886874261880867) (lf 129205167055019) (lf 129205167055019)) (node (lf 1540295949585891350) (lf 8855301941074556616748) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 7986896983) (lf 76968230027276) (lf 7986896983) (lf 7986896983))) (node (node (lf 13892706443) (lf 864770297789153296) (lf 13892706443) (lf 13892706443)) (node (lf 2040001) (lf 8855211853688846254096) (lf 2040001) (lf 2040001)) (node (lf 1827031) (lf 9298113881832055013440) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 13288128548) (lf 1056891) (lf 1056891))) (node (node (lf 1261021641035644936) (lf 774711505823563816) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1459221260487139394) (lf 7822203197156533583896) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 66528037642281) (lf 1564692) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178773) (lf 13154287684) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 981891933365026870) (lf 1400995) (lf 1400995)) (node (lf 7583965263) (lf 7822239234749645635624) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 120959097602128) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 11611234445) (lf 1080983770423492698) (lf 11611234445) (lf 11611234445)) (node (lf 2039961) (lf 9150666019036560490540) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515496) (lf 108861046964236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 720655664502898824) (lf 878287699444989976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16845856939) (lf 7084387473004291375120) (lf 16845856939) (lf 16845856939)) (node (lf 1990885) (lf 8855419056655101018196) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 1044956066809085988) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 981891932425502760) (lf 14698127515) (lf 14698127515)) (node (lf 15503843527) (lf 9298140881439586730008) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063144) (lf 14966226980) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440927) (lf 950352) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 96218610196615) (lf 1135009371618508858) (lf 96218610196615) (lf 96218610196615)) (node (lf 120410819158163) (lf 9298086847040151207976) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541484) (lf 9126969352) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887652997286160605194) (lf 3539327) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 855780147877691534) (lf 9297843639466133225488) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139083) (lf 9298086850338686091310) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255332443) (lf 945847186716147732) (lf 8255332443) (lf 8255332443))) (node (node (lf 46730922074131) (lf 963877532842246168) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953428125) (lf 8855391997673941401616) (lf 12953428125) (lf 12953428125)) (node (lf 7047258181) (lf 860280996443275272) (lf 7047258181) (lf 7047258181)) (node (lf 1056833) (lf 7748515307749944885286) (lf 1056833) (lf 1056833))) (node (node (lf 14832345243) (lf 878307491996762156) (lf 14832345243) (lf 14832345243)) (node (lf 1663051) (lf 7600833263271384809500) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1004410480452206634) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 909834884653596740) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 15637749927) (lf 1135012670153392192) (lf 15637749927) (lf 15637749927)) (node (lf 46734814781461) (lf 8855220876281263800364) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 9127215112) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6346382602072256233604) (lf 138549404860483) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512784544503578646) (lf 6862945479326081286160) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725718605853) (lf 8855392018564662329398) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 945864778902454292) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5838921751) (lf 878304192388087836) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 6346436649659320827928) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 122604942032908) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 8117513241818613563434) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 837765199141748782) (lf 1826977) (lf 1826977)) (node (lf 14832722117) (lf 8043645193033766928412) (lf 14832722117) (lf 14832722117)) (node (lf 16980484331) (lf 1564752) (lf 16980484331) (lf 16980484331)) (node (lf 3473719) (lf 111058459689034) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 1335429) (lf 1335429)) (node (lf 532513) (lf 1116999921649516590) (lf 532513) (lf 532513)) (node (lf 44535523106831) (lf 7600833269868454576168) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 1004413780731969604) (lf 7449731119) (lf 7449731119))) (node (node (lf 6198790635083801870468) (lf 3441009) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8633859947400709554314) (lf 981901280086278228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134423) (lf 8043708252224643252268) (lf 14430134423) (lf 14430134423)) (node (lf 16712130803) (lf 765688905285795852) (lf 16712130803) (lf 16712130803))) (node (node (lf 7600842263877932630150) (lf 954852740864573456) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953395353) (lf 7084333429808762830864) (lf 12953395353) (lf 12953395353)) (node (lf 193522637176864) (lf 9150666030031676768320) (lf 193522637176864) (lf 193522637176864)) (node (lf 1007727) (lf 14764703780) (lf 1007727) (lf 1007727))) (node (node (lf 1319065) (lf 878297596123529256) (lf 1319065) (lf 1319065)) (node (lf 11953940565910645915652) (lf 7822257240352062128152) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044840) (lf 14966226964) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375385) (lf 127556637229126) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923201055662114) (lf 864793393975787578) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1513271052884099088) (lf 9150422822457658785832) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129722695761) (lf 14966227024) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 129753983303820) (lf 1135026965952036954) (lf 129753983303820) (lf 129753983303820)) (node (lf 67626206978131) (lf 7084387489496965791790) (lf 67626206978131) (lf 67626206978131)) (node (lf 1693423836756623464) (lf 120955675049996) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 87970662154376) (lf 878296495538143256) (lf 87970662154376) (lf 87970662154376)) (node (lf 12953542829) (lf 7822284257551779889168) (lf 12953542829) (lf 12953542829)) (node (lf 1990887) (lf 9298239993616737894484) (lf 1990887) (lf 1990887)) (node (lf 1958079) (lf 129750157590564) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 1080971124227833896) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 6420223628153316507676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 14966636582) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 14093811794) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 2617368583) (lf 2617368583)) (node (lf 6715398561535624495238) (lf 954868679756480547) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 133605092909203) (lf 9298113868637915480104) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986913395) (lf 9127100424) (lf 7986913395) (lf 7986913395))) (node (node (lf 95117487743115) (lf 92369916026920) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 6715317483540607893520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407790235) (lf 9150539919346505515054) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 13288128532) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046451145187346) (lf 1135014318682636312) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 2072749) (lf 8855401004873196158992) (lf 2072749) (lf 2072749)) (node (lf 7315693605) (lf 105012487667720) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 8560280133385698639910) (lf 17249018097) (lf 17249018097))) (node (node (lf 990879889489084556) (lf 963864889196724268) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979607051) (lf 8855211860285916020764) (lf 58829979607051) (lf 58829979607051)) (node (lf 62129722712109) (lf 122606955954218) (lf 62129722712109) (lf 62129722712109)) (node (lf 3359023) (lf 107759924805700) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541129293831) (lf 3260771) (lf 22541129293831) (lf 22541129293831)) (node (lf 1400875) (lf 954876376337989699) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 7822239236948668891180) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 9127460872) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3154255887) (lf 878287698908119056) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220062870) (lf 8043537100045640073232) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718556701) (lf 8855392020763685584954) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419804) (lf 990907372917112852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 927848736091652124) (lf 12282159251) (lf 12282159251)) (node (lf 1581217) (lf 7822176175558769311768) (lf 1581217) (lf 1581217)) (node (lf 16577798375) (lf 12818939916) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 655410) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 878307492130979886) (lf 1826971) (lf 1826971)) (node (lf 14832722061) (lf 8043708243428550230044) (lf 14832722061) (lf 14832722061)) (node (lf 16980517101) (lf 14967079004) (lf 16980517101) (lf 16980517101)) (node (lf 3391803) (lf 115456506216528) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 8191210140627507527822) (lf 954858784151855150) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906611341) (lf 9150539909450900865052) (lf 15906611341) (lf 15906611341)) (node (lf 16980484269) (lf 15839518828) (lf 16980484269) (lf 16980484269))) (node (node (lf 9740061023700435124228) (lf 3228009) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438747488267) (lf 981897981551394894) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832804051) (lf 7084387488397454164012) (lf 14832804051) (lf 14832804051)) (node (lf 13724936101522781798484) (lf 7748515291257270468616) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301723143) (lf 783715955024183312) (lf 5301723143) (lf 5301723143)) (node (lf 12953510057) (lf 6715389541134645952528) (lf 12953510057) (lf 12953510057)) (node (lf 14832853149) (lf 8855365002464456196160) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180253) (lf 91264834125860) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7896026202252887867526) (lf 981891931620196380) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 6862963498122637312024) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1004411577950584844) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 108864805060676) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 864779649611399312) (lf 864791194952532022) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 113813078204559) (lf 9150359772062875484200) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 122608700784708) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885804043) (lf 3178869) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964965) (lf 1117009268907638868) (lf 59926403964965) (lf 59926403964965)) (node (lf 16711868629) (lf 8043735273822407524396) (lf 16711868629) (lf 16711868629)) (node (lf 16577781975) (lf 91268860657676) (lf 16577781975) (lf 16577781975))) (node (node (lf 44532435656713) (lf 1080953530431176720) (lf 44532435656713) (lf 44532435656713)) (node (lf 1531963) (lf 9150368766067990708240) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 9150539936938691559502) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 990899676335603748) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 878307491728326696) (lf 6107144219) (lf 6107144219)) (node (lf 14295801989) (lf 7822347312344609701912) (lf 14295801989) (lf 14295801989)) (node (lf 136905372803301) (lf 14965686308) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375389) (lf 127556905664586) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 4630683653) (lf 4630683653)) (node (lf 30239724216359) (lf 954870335869190202) (lf 30239724216359) (lf 30239724216359)) (node (lf 63228026216531) (lf 9150449844055423057960) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242064) (lf 129757338304620) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 1135043458626453624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12765696388745191374922) (lf 7822284274044454305838) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 17249018089) (lf 294932) (lf 17249018089) (lf 17249018089))) (node (node (lf 5570207763) (lf 878304192119652376) (lf 5570207763) (lf 5570207763)) (node (lf 2072763) (lf 9298023783451228373008) (lf 2072763) (lf 2072763)) (node (lf 1925283) (lf 14965792804) (lf 1925283) (lf 1925283)) (node (lf 1056893) (lf 111061815083046) (lf 1056893) (lf 1056893))) (node (node (lf 51129237069845) (lf 819749701120606252) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630345) (lf 8855193845887406506012) (lf 1630345) (lf 1630345)) (node (lf 16846266603) (lf 1004418176765280294) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 15570206824) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 963877535526600768) (lf 1384489) (lf 1384489)) (node (lf 8929206032956583854226) (lf 9298140890235679752232) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896947) (lf 7231871349203642138632) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940485) (lf 107215269134371) (lf 9731940485) (lf 9731940485)) (node (lf 11289920813158002606098) (lf 8043483056850111528976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 9150666020136072118318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 15570108436) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910035) (lf 774704902311346204) (lf 1677910035) (lf 1677910035)) (node (lf 516155) (lf 6198808653873847435288) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 1004413776705437704) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 11409162282) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 1080958476085649452) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 7822203199355556839452) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314408036) (lf 13154902084) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522863) (lf 1044942873474957380) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155655) (lf 3473729) (lf 155655) (lf 155655)) (node (lf 4362346525) (lf 981880387217866798) (lf 4362346525) (lf 4362346525)) (node (lf 129757137682572) (lf 9298140883638609985564) (lf 129757137682572) (lf 129757137682572)) (node (lf 7584211047) (lf 122609640030258) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731907719) (lf 3195245) (lf 9731907719) (lf 9731907719)) (node (lf 96218878664843) (lf 1117005970372755534) (lf 96218878664843) (lf 96218878664843)) (node (lf 1761367) (lf 7822284272944942678060) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 945830696323792904) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745239183) (lf 837759150552727568) (lf 11745239183) (lf 11745239183)) (node (lf 16711606425) (lf 7822194185559232315408) (lf 16711606425) (lf 16711606425)) (node (lf 16980353181) (lf 8043735284817523802176) (lf 16980353181) (lf 16980353181)) (node (lf 17249050845) (lf 990885382684229668) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330320810210796666888) (lf 1134996726765027356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1663171) (lf 9150359763266782461976) (lf 1663171) (lf 1663171)) (node (lf 62129454243881) (lf 1004418175020449804) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457297) (lf 120959433146436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 954870335600754742) (lf 352291) (lf 352291)) (node (lf 1071978770998050958) (lf 8855220874082240544808) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 122609103142986) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 3375481) (lf 5033517067) (lf 5033517067)) (node (lf 1351139264859291684) (lf 1080981571400237142) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 2040021) (lf 8855401020266358947884) (lf 2040021) (lf 2040021)) (node (lf 2039929) (lf 765688910251900940) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 1134996725959720976) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751532957909018) (lf 7822239221555506102288) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106994141370981130044981282) (lf 9298239990318203011150) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 127550328799268) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 963862690173468712) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 9150539907251877609496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803241) (lf 14965932068) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522845) (lf 14764703824) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 13221601413) (lf 13221601413)) (node (lf 56628540137479) (lf 981891933633462330) (lf 56628540137479) (lf 56628540137479)) (node (lf 102158438020455122562727954) (lf 8043708250025619996712) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 76974940848136) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 24740957921293) (lf 3441023) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 7600743184681767469072) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510733439179) (lf 9298023799943902789678) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615731) (lf 7784923156) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161240211) (lf 954852741401444376) (lf 14161240211) (lf 14161240211)) (node (lf 1581229) (lf 9150512881256066826256) (lf 1581229) (lf 1581229)) (node (lf 1876069) (lf 105012487553032) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 127554489745446) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875818004) (lf 864785690750451747) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15637979273) (lf 6715389547731715719196) (lf 15637979273) (lf 15637979273)) (node (lf 16040943787) (lf 122606687518758) (lf 16040943787) (lf 16040943787)) (node (lf 3424553) (lf 891820486144081988) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 1080971125838446656) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327672045651) (lf 6862972516317008347180) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 8117315064743311228936) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246853) (lf 119859854393379) (lf 10537246853) (lf 10537246853)) (node (lf 65424633258023) (lf 6346436645261274316816) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869853) (lf 9298023804341949300790) (lf 6241869853) (lf 6241869853)) (node (lf 9298289549712696230074) (lf 945863679390810132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 819744752848519196) (lf 3691175955) (lf 3691175955)) (node (lf 1564859) (lf 8043483061248158040088) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 1062954524547579912) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 129753781469226) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 1135014320024813612) (lf 1319063) (lf 1319063)) (node (lf 15772377291) (lf 8855274910680699322396) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314358828) (lf 13557555274) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3326259) (lf 8117513257211776352326) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1106053) (lf 1106053)) (node (lf 270361) (lf 1080959575597277230) (lf 270361) (lf 270361)) (node (lf 44535523139655) (lf 6715389554328785485864) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960495) (lf 891820491177246788) (lf 7449960495) (lf 7449960495))) (node (node (lf 10268844169) (lf 3211631) (lf 10268844169) (lf 10268844169)) (node (lf 129204361715851) (lf 963886874261880899) (lf 129204361715851) (lf 129204361715851)) (node (lf 1540295949585793046) (lf 9150449846254446313516) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 7986896951) (lf 9395404812) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 11745222791) (lf 11745222791)) (node (lf 1384601) (lf 9150359758868735950864) (lf 1384601) (lf 1384601)) (node (lf 1827023) (lf 8855401031261475225664) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 13556596772) (lf 1056887) (lf 1056887))) (node (node (lf 1261025489527685128) (lf 774711499381112872) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1459212463387459588) (lf 8855220865286147522584) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282196226605860044900) (lf 1826836) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277077) (lf 13288210502) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 24741763391493) (lf 1080971125167358006) (lf 24741763391493) (lf 24741763391493)) (node (lf 5436465169) (lf 8855256902879259574312) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946281) (lf 122610311200848) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 15906218155) (lf 1117012565295038554) (lf 15906218155) (lf 15906218155)) (node (lf 136353804877976) (lf 9298239971626505338924) (lf 136353804877976) (lf 136353804877976)) (node (lf 13872528070710259515496) (lf 111060070252556) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 79724123619464) (lf 756694357796782104) (lf 79724123619464) (lf 79724123619464)) (node (lf 16845856923) (lf 7600896307069098344464) (lf 16845856923) (lf 16845856923)) (node (lf 1876163) (lf 9150566961834990714964) (lf 1876163) (lf 1876163)) (node (lf 2023647) (lf 1062970465587003428) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 1080956277062172707) (lf 12550627475) (lf 12550627475)) (node (lf 13893165191) (lf 9150666008041444212760) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 1004396186532397094) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 120960372670546) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 1543577607) (lf 1543577607)) (node (lf 127005338443943) (lf 1135014320964337722) (lf 127005338443943) (lf 127005338443943)) (node (lf 133604958691475) (lf 8043735271623384268840) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541480) (lf 882780298318872584) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887652997285959254020) (lf 89619861889040) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 6198808649475800924176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139035) (lf 7896161322331974303790) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255332411) (lf 91267250044948) (lf 8255332411) (lf 8255332411))) (node (node (lf 15944596496389) (lf 981874339165716504) (lf 15944596496389) (lf 15944596496389)) (node (lf 16980123821) (lf 9150539902853831098384) (lf 16980123821) (lf 16980123821)) (node (lf 7047258149) (lf 9127321608) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 882796794214907942) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805813389) (lf 927836092177694764) (lf 10805813389) (lf 10805813389)) (node (lf 58829979639883) (lf 7822194192156302082076) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444023324234301610) (lf 891817740988891178) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375405) (lf 945863679390908484) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1135014321366990912) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327135158293) (lf 9297942734051098345516) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159701) (lf 107761266884616) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1171471) (lf 734170311808974864) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503480342) (lf 7084306408210998558736) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389369941) (lf 9298113876334496874550) (lf 8389369941) (lf 8389369941)) (node (lf 70926889558125) (lf 945866977925742612) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10268893331) (lf 864780749122306076) (lf 10268893331) (lf 10268893331)) (node (lf 175926223028256) (lf 6420223625954293252120) (lf 175926223028256) (lf 175926223028256)) (node (lf 7986798631) (lf 1004393985764278284) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 13153894450) (lf 3350935) (lf 3350935))) (node (node (lf 1269911) (lf 864786790262095907) (lf 1269911) (lf 1269911)) (node (lf 15906463941) (lf 8855301932278463594524) (lf 15906463941) (lf 15906463941)) (node (lf 15906726061) (lf 1826896) (lf 15906726061) (lf 15906726061)) (node (lf 3506487) (lf 8117513259410799607882) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 10805813401) (lf 1135002774548742190) (lf 10805813401) (lf 10805813401)) (node (lf 61028197556295) (lf 7822194198753371848744) (lf 61028197556295) (lf 61028197556295)) (node (lf 110620845065368920025317422) (lf 107764957970500) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 1080980466318344227) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16577650887) (lf 8855364991469339918380) (lf 16577650887) (lf 16577650887)) (node (lf 16712130791) (lf 9395535884) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 954870333050617872) (lf 1187857) (lf 1187857)) (node (lf 16711688361) (lf 7600842263873569800208) (lf 16711688361) (lf 16711688361)) (node (lf 1585337443753263136) (lf 9298239982621621616704) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 974959) (lf 15570108452) (lf 974959) (lf 974959))) (node (node (lf 1253513) (lf 819747502097350696) (lf 1253513) (lf 1253513)) (node (lf 1745093) (lf 7600923333064909127704) (lf 1745093) (lf 1745093)) (node (lf 13282196226605860028456) (lf 122606686879780) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3408153) (lf 129755660517446) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 878307492936286266) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 7600923341861002149928) (lf 1728595) (lf 1728595)) (node (lf 70926084186193) (lf 1004423677276291154) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 1117024662070427760) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 7822257252446690033710) (lf 67626206978123) (lf 67626206978123)) (node (lf 1693423836756607080) (lf 127552744914956) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1204243) (lf 783715955561054232) (lf 1204243) (lf 1204243)) (node (lf 12953542813) (lf 7896071233846752313360) (lf 12953542813) (lf 12953542813)) (node (lf 1892547) (lf 9298276022413756923988) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 93469628776486) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 1116985077504344104) (lf 14698373275) (lf 14698373275)) (node (lf 1630405) (lf 7084306414808068325404) (lf 1630405) (lf 1630405)) (node (lf 7449960491) (lf 122606686978086) (lf 7449960491) (lf 7449960491)) (node (lf 3195173) (lf 127558113624156) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3539287) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707362447522) (lf 954868685058244672) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605361344659) (lf 8855401018067335692328) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255348851) (lf 882780298319003656) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940491) (lf 94568939282476) (lf 9731940491) (lf 9731940491)) (node (lf 32439284424723) (lf 7084252365015470014480) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675210) (lf 9298113871936450363438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 13556596756) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981044251920580612) (lf 756694358065217564) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2072733) (lf 9298122862643030704144) (lf 2072733) (lf 2072733)) (node (lf 7852564549) (lf 882810539452432392) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 11408916522) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 981879287706239020) (lf 270363) (lf 270363)) (node (lf 12175328519692063694914) (lf 9150359765465805717532) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930661) (lf 516146) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408175) (lf 8117513256112264724548) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 13745036271621) (lf 13745036271621)) (node (lf 32438747504683) (lf 954876383787122766) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135043605) (lf 7896026213243641315372) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 120955406614536) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301739535) (lf 756694357259911184) (lf 5301739535) (lf 5301739535)) (node (lf 1581239) (lf 8855193839290336739344) (lf 1581239) (lf 1581239)) (node (lf 14832853205) (lf 9150539925943575281722) (lf 14832853205) (lf 14832853205)) (node (lf 14020102025499227619436) (lf 115456506216468) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642899) (lf 954852741669879836) (lf 14429642899) (lf 14429642899)) (node (lf 2105537) (lf 8855193843688383250456) (lf 2105537) (lf 2105537)) (node (lf 15638257831) (lf 14966423564) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 14764703794) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 927837191689322542) (lf 1237135) (lf 1237135)) (node (lf 15906463885) (lf 8855364982673246896156) (lf 15906463885) (lf 15906463885)) (node (lf 139104396091565) (lf 15570108479) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440955) (lf 129750157590608) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 954870335063883822) (lf 1318945) (lf 1318945)) (node (lf 129757137682628) (lf 9298113862040845713436) (lf 129757137682628) (lf 129757137682628)) (node (lf 9298240007368016167084) (lf 1564788) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9740061028098481635332) (lf 3309929) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 58827831894059) (lf 1080977171206242382) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916741) (lf 8855274919476792344620) (lf 14295916741) (lf 14295916741)) (node (lf 13724936103172250566740) (lf 882780301540491272) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 5301985295) (lf 5301985295)) (node (lf 16711688375) (lf 6862963493724590800912) (lf 16711688375) (lf 16711688375)) (node (lf 139103053766813) (lf 9150512907644345892928) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599021) (lf 990883183660941348) (lf 16980599021) (lf 16980599021))) (node (node (lf 1253401) (lf 1080953531236483100) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 7084324427007554584600) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 909832137485139980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 111063828348996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 878307492667850806) (lf 1335331) (lf 1335331)) (node (lf 131405532684431) (lf 9297933724652820332584) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 1062972120894373958) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033287691) (lf 3277173) (lf 5033287691) (lf 5033287691)) (node (lf 59926403964941) (lf 1135023667417153620) (lf 59926403964941) (lf 59926403964941)) (node (lf 2040023) (lf 8855392013067104190508) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 8560036924712169029644) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 1080971122617221136) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 32439015923739) (lf 9297942718657935556624) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 9298113889528636407886) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 1044942872669356068) (lf 2105567) (lf 2105567))) (node (node (lf 3959644179) (lf 927848736896958504) (lf 3959644179) (lf 3959644179)) (node (lf 1630279) (lf 8855364980474223640600) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 122608700391460) (lf 16175145189) (lf 16175145189)) (node (lf 3391773) (lf 129755928952906) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 56628003282983) (lf 963872585778118714) (lf 56628003282983) (lf 56628003282983)) (node (lf 50033618214931) (lf 9298023796645367906344) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323209296) (lf 630578715964833800) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 24740957888523) (lf 3359103) (lf 24740957888523) (lf 24740957888523)) (node (lf 11142328850567594819598) (lf 5756068777307456864272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12765561280206010400794) (lf 8043645202929371578414) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105593) (lf 107756703219732) (lf 2105593) (lf 2105593))) (node (node (lf 3422740499) (lf 864780748853870616) (lf 3422740499) (lf 3422740499)) (node (lf 12550774941) (lf 7822347307946563190800) (lf 12550774941) (lf 12550774941)) (node (lf 1990851) (lf 1826879) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 11140726822) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 878301994438541356) (lf 51129237020685) (lf 51129237020685)) (node (lf 15637995657) (lf 9150341751067296202780) (lf 15637995657) (lf 15637995657)) (node (lf 15906726091) (lf 1004423674323501094) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 15838642284) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 981890282822516800) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929206034056095482002) (lf 9150666016837537234984) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332435) (lf 7305658325498614562824) (lf 8255332435) (lf 8255332435))) (node (node (lf 95118293082253) (lf 105564055560256) (lf 95118293082253) (lf 95118293082253)) (node (lf 11289920815357025861650) (lf 8855139796094808195088) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 9298239972726016966702) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 15838576660) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910023) (lf 878296495806578716) (lf 1677910023) (lf 1677910023)) (node (lf 516151) (lf 6346382606463792283672) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 105012487913480) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 115460130095146) (lf 3219847) (lf 3219847))) (node (node (lf 516111) (lf 1116987276527599660) (lf 516111) (lf 516111)) (node (lf 14698537163) (lf 8855220867485170778140) (lf 14698537163) (lf 14698537163)) (node (lf 13429734148749317144620) (lf 14966882372) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3162419) (lf 1062957271984472132) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 286727) (lf 3506497) (lf 286727) (lf 286727)) (node (lf 270365) (lf 981891932828155950) (lf 270365) (lf 270365)) (node (lf 1062970471896088716) (lf 9150666010240467468316) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7584211023) (lf 127556167467058) (lf 7584211023) (lf 7584211023))) (node (node (lf 11342520455) (lf 3244397) (lf 11342520455) (lf 11342520455)) (node (lf 129204361732267) (lf 1135020366734786638) (lf 129204361732267) (lf 129204361732267)) (node (lf 1540295949585891398) (lf 7896071249239915102252) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 8121147479) (lf 8560280116893024223240) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 878304191582781456) (lf 13892722831) (lf 13892722831)) (node (lf 1581225) (lf 7895981161854204739600) (lf 1581225) (lf 1581225)) (node (lf 1135028616763703452) (lf 8855392024062220468288) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980484317) (lf 409636) (lf 16980484317) (lf 16980484317))) (node (node (lf 10330320810210796666888) (lf 1135014318951071772) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1728707) (lf 9297933715856727310360) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 1062972117002059788) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490065) (lf 127556503011396) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 963877534855512118) (lf 417827) (lf 417827)) (node (lf 1071978770998018190) (lf 9150368779262130241576) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 1004423676739420234) (lf 16040714415) (lf 16040714415))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 1351139264859291660) (lf 1135024764781297750) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1745049) (lf 8855419034664868462636) (lf 1745049) (lf 1745049)) (node (lf 66528440393833) (lf 9395650572) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520417976457) (lf 1135014318145765392) (lf 88520417976457) (lf 88520417976457)) (node (lf 11585104751532957843482) (lf 7896026197850478526480) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892581) (lf 8855401042256591503444) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 990907372917112868) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 963877533915988008) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504384708614) (lf 9298113859841822457880) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145129) (lf 122610311200804) (lf 16175145129) (lf 16175145129)) (node (lf 3359007) (lf 15570108496) (lf 3359007) (lf 3359007)))) (node (node (node (lf 107761535877253) (lf 3342675) (lf 107761535877253) (lf 107761535877253)) (node (lf 88859811084653856798556166) (lf 1080966176089964602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410953392339) (lf 8855364989270316662824) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 8559919828922833928200) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 24740957888517) (lf 3473791) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403384971407) (lf 7822104113566684741648) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003542139091) (lf 7822347324439237607470) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615707) (lf 11140382740) (lf 8389615707) (lf 8389615707))) (node (node (lf 115459056910483) (lf 954870333587488792) (lf 115459056910483) (lf 115459056910483)) (node (lf 1581213) (lf 9298086833846011674640) (lf 1581213) (lf 1581213)) (node (lf 7315726437) (lf 122604673597448) (lf 7315726437) (lf 7315726437)) (node (lf 1056881) (lf 129753513033766) (lf 1056881) (lf 1056881))) (node (node (lf 10478164982626875817996) (lf 864785697394393132) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1908873) (lf 6862963500321660567580) (lf 1908873) (lf 1908873)) (node (lf 16846250187) (lf 12819185706) (lf 16846250187) (lf 16846250187)) (node (lf 3162411) (lf 909834882237677636) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (node (lf 1333122667058085924) (lf 1116998271643877440) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 51132995624981) (lf 7084333445201925619756) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315731) (lf 93467615510536) (lf 16846315731) (lf 16846315731))) (node (node (lf 11610988677) (lf 119857706909763) (lf 11610988677) (lf 11610988677)) (node (lf 65424633258007) (lf 6420223621556246741008) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605909) (lf 7822347328837284118582) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 990899676335603732) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 878301993364799516) (lf 5838659603) (lf 5838659603)) (node (lf 1564855) (lf 8855139800492854706200) (lf 1564855) (lf 1564855)) (node (lf 7986815079) (lf 1062972116733624328) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 11409457194) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 819750800632234030) (lf 1319055) (lf 1319055)) (node (lf 14698504331) (lf 7600923335263932383260) (lf 14698504331) (lf 14698504331)) (node (lf 139104396091627) (lf 14966931530) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359031) (lf 8707854103567829532742) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 1138821) (lf 1138821)) (node (lf 4362346513) (lf 1080971124630487086) (lf 4362346513) (lf 4362346513)) (node (lf 61028331806795) (lf 6862963506918730334248) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449927759) (lf 1004411581708681284) (lf 7449927759) (lf 7449927759))) (node (node (lf 11342585993) (lf 3285391) (lf 11342585993) (lf 11342585993)) (node (lf 6862972516324592599178) (lf 963886881576763476) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14430134471) (lf 9298023798844391161900) (lf 14430134471) (lf 14430134471)) (node (lf 7986798647) (lf 990868890009632780) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 13892706439) (lf 13892706439)) (node (lf 2039977) (lf 9297933711458680799248) (lf 2039977) (lf 2039977)) (node (lf 193522637176912) (lf 8855419045659984740416) (lf 193522637176912) (lf 193522637176912)) (node (lf 1056879) (lf 655396) (lf 1056879) (lf 1056879))) (node (node (lf 1261025489527668744) (lf 878296496611885096) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1459221259480481796) (lf 7084369463003828371480) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040680) (lf 12818448404) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293461) (lf 115462009143366) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 55528357437477) (lf 1135007172595253302) (lf 55528357437477) (lf 55528357437477)) (node (lf 62127843434513) (lf 7822257249148155150376) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946257) (lf 129757338239056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 1117012567442522202) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794139) (lf 9298276000423524368428) (lf 1794139) (lf 1794139)) (node (lf 1693423836756623476) (lf 9395896332) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 87970662170764) (lf 878294296514854936) (lf 87970662170764) (lf 87970662170764)) (node (lf 1126004372998013082) (lf 7896044212248988041232) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 9298140914424935563348) (lf 1876131) (lf 1876131)) (node (lf 2023615) (lf 1062977062656868388) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 1080956280485314600) (lf 14698111123) (lf 14698111123)) (node (lf 15503909063) (lf 9298239960631389061144) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 11140587558) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 127557442535506) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 927847087293972544) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361377491) (lf 8855392010868080934952) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663525096) (lf 945830694041583624) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9887652997286160605188) (lf 107212852977692) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664260750) (lf 6346382602065745772560) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 8043735274921919152174) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266875) (lf 11408850964) (lf 8255266875) (lf 8255266875))) (node (node (lf 46731190542357) (lf 1080971123154092056) (lf 46731190542357) (lf 46731190542357)) (node (lf 16980123805) (lf 9298113855443775946768) (lf 16980123805) (lf 16980123805)) (node (lf 7852630117) (lf 12818907144) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 1044926379995037734) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832378013) (lf 927848737165393964) (lf 14832378013) (lf 14832378013)) (node (lf 50033081278475) (lf 7895981168451274506268) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941613) (lf 105014769614890) (lf 1941613) (lf 1941613)) (node (lf 3391789) (lf 990899676335702084) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 15637749897) (lf 954876376337989667) (lf 15637749897) (lf 15637749897)) (node (lf 64327672045637) (lf 6863008545114027376684) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415253) (lf 108860778528776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1140973579) (lf 878285499884830736) (lf 1140973579) (lf 1140973579)) (node (lf 12282290327) (lf 7600815242275805528080) (lf 12282290327) (lf 12282290327)) (node (lf 6241820701) (lf 8855401025763917086774) (lf 6241820701) (lf 6241820701)) (node (lf 70926889558109) (lf 115454224498708) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10268893319) (lf 878307490923020316) (lf 10268893319) (lf 10268893319)) (node (lf 1441222253865320480) (lf 7084306412609045069848) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6912794663) (lf 860280996711710732) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 13288128562) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 864786796906020910) (lf 1269903) (lf 1269903)) (node (lf 13624713357) (lf 9298023790048298139676) (lf 13624713357) (lf 13624713357)) (node (lf 139104396091621) (lf 14966997074) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522871) (lf 990907372917112912) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1138823) (lf 1138823)) (node (lf 10805813393) (lf 1135014320159031342) (lf 10805813393) (lf 10805813393)) (node (lf 12322920481182758551566) (lf 7895981175048344272936) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194347) (lf 122608700489796) (lf 16175194347) (lf 16175194347))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 8633913991695749628042) (lf 1080980469741125716) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430036119) (lf 9150512896649229615148) (lf 14430036119) (lf 14430036119)) (node (lf 16712130743) (lf 990868890009763852) (lf 16712130743) (lf 16712130743))) (node (node (lf 44531361898509) (lf 963877532305375248) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711688345) (lf 7822203192758487072784) (lf 16711688345) (lf 16711688345)) (node (lf 193522637078560) (lf 7896161339924160348238) (lf 193522637078560) (lf 193522637078560)) (node (lf 14093889000144529899582) (lf 15838576676) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1269787) (lf 878301994170105896) (lf 1269787) (lf 1269787)) (node (lf 1876165) (lf 7822284261949826400280) (lf 1876165) (lf 1876165)) (node (lf 136905372803303) (lf 516132) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424537) (lf 13288505414) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 2483134469) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 927843788759089210) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 50033618231379) (lf 7822284270745919422504) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084153425) (lf 1062972121699680338) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 1135039058432458864) (lf 61026049777679) (lf 61026049777679)) (node (lf 51133398212635) (lf 8043618181331607306286) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130793) (lf 129751768203276) (lf 16712130793) (lf 16712130793))) (node (node (lf 1543675923) (lf 878297595049787416) (lf 1543675923) (lf 1543675923)) (node (lf 16980123835) (lf 8043645186436697161744) (lf 16980123835) (lf 16980123835)) (node (lf 1892515) (lf 9298239994716249522262) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 11140481062) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 1134999476013858856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15637995717) (lf 7600815248872875294748) (lf 15637995717) (lf 15637995717)) (node (lf 8255266891) (lf 1004410480183771174) (lf 8255266891) (lf 8255266891)) (node (lf 3227941) (lf 129757136912476) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 4764917767) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 954868679756505152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056162730178) (lf 9298122875837170237480) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 74772159692808) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 95668450910254) (lf 10537246859) (lf 10537246859)) (node (lf 63225878470707) (lf 7600761199080276983824) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191345281055680184474) (lf 8855401021365870575662) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 655380) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981046450943836164) (lf 878294296783290396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16979959965) (lf 9298140877041540218896) (lf 16979959965) (lf 16979959965)) (node (lf 7852564517) (lf 1004410478170505224) (lf 7852564517) (lf 7852564517)) (node (lf 17248952513) (lf 107763548586026) (lf 17248952513) (lf 17248952513))) (node (node (lf 270359) (lf 981891932693938220) (lf 270359) (lf 270359)) (node (lf 12175256455500754599946) (lf 9297933718055750565916) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722662957) (lf 1564722) (lf 62129722662957) (lf 62129722662957)) (node (lf 3440943) (lf 945863681672626244) (lf 3440943) (lf 3440943)))) (node (node (node (lf 22541129293829) (lf 3342691) (lf 22541129293829) (lf 22541129293829)) (node (lf 58827026571307) (lf 963883580894396494) (lf 58827026571307) (lf 58827026571307)) (node (lf 12544308438262509879364) (lf 8855256905078282829868) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936103172250681444) (lf 127552476479496) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154239499) (lf 878294295977984016) (lf 3154239499) (lf 3154239499)) (node (lf 1499305) (lf 9150341744470226436112) (lf 1499305) (lf 1499305)) (node (lf 139103053766869) (lf 8855419042361449857082) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020102025499227619420) (lf 120954064437268) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159239) (lf 954870333855924252) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 9150341748868272947224) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 882810539720867852) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 15570108466) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 927848737299611694) (lf 1826967) (lf 1826967)) (node (lf 15906611397) (lf 9298086840443081441308) (lf 15906611397) (lf 15906611397)) (node (lf 16175177901) (lf 15570821224) (lf 16175177901) (lf 16175177901)) (node (lf 3473723) (lf 990907374527807570) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p36093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeea232c38f08c9452e311900e89cb144427244e18a22138226fc51109bd138e28884e2a23f0e2c88f50e1871e438286cc23321b117a611885e8a293189432a514782860b94859815ea28b04e48a1c06b04bd1e9e28d886b117e1e9c1b281a3208a073c07a80c3026145060c8913f90da1e7e458879ea27b09f478442d784b609842c082d6a2770b4c08a810d01351ec63d881e8a27313d487a5137808a0e6289ac15f2267432c1cc47cd91621f32898c7f510b721cc42d47f191621fc2897c6250c9d44b6086912b844204e2894c6830732449e40e88a89dab050c7aa4ed19da23b52892c7971151448e035911d04bd448639e82d10409447e03985850775447608a811100610e661c08398a22f14f4012825e9ea71d4c28d4ed38ea613dc0ab9101213e445a768ced11da611f47a94ed188ea11c4768511b89ee43d288cc371021a40d288bc20d222b068c0e651138e96442c21f885f10c2232445f886910aa146c0ef8492a2231d2c27b9101221f083c886c875039a1eb640987aca1eb086c87a510b83561b64797c43f09913c967978f231d8e11bc79251098c42187c2a55107841e13dc882c74b0a361acc881c86d115f22c44575101841e13dc28d50fda1fa343a87fc20d21e943f668a843f1a2d43ee2be85b29fff04ec40a4fe19dfe3f842398ffe9eb31c8c39587109eab0e04022815d21960e6276aced51eb211cc7aa4d9b9b3639042398e24a1f33e4c77484731f7543de3ab908121be152a87ac75321e7146c8448378a1e3069421f84c6a1df0e342e9854aa1db16ec050852d051221fc3e9c8050fa543ae00e8025013543a686f90e2a1cf008404d50e58a2612d2871c06704c14386288851308bd437e2c185810e790b9611782e49e5f3cbc764846b1d953cbe23c84731e5d42063ab908088c70e3c23150dd910e1dee433877a9fa73e7c7d484151f653f367e68fd3082a3f6a86dc2310afa09723bac0fb058d15d62ba866505da14b4128877510fd43662e980bf05390b661b882d8a1af154c2cc4fd18b7617047e850d58c5a18a42a5439587020e52869c22d01420a2a867c7430dfd406e1c285c12036433a868c0410735433e11680ad05150e6e2ac839a903b219c40e479790ce1e5a866c381038e413483e90cb903e1e664028798a19314e429d86eca18f14c429986eca023161480850c58e5a1cbc1d88428a18718441b480fb058943060868136a17f1d1480150bd8c22178432243778e8e0dda85dc74f0872147285cc3810ab20e5a85bc0a120c942d63e787baa16704ec3c950b18db61d5439e50af8716145428983ba8fcf02b4144413b916e1f9a09ac13b03de04d2856c10f02653f9e856855f0ab63f9a856cf290aae3caa7fecf1104ce3d027ecd0ad1fb215747fe50ad8aae15647ed42f386ce0bca855c03b072e020c854c779102d400e1b19002a14f00ec1cb50a5871601b408c83baa147201c3edc8c90fb5428676282671d9d427e435909d917e1e9a814d029106d1b6e36e86db0a95426e1119099821a04e284bcf171e8e099c73d425f8462097a808c231202142561c58223027201b408783baa127069426550918c22191a216c515023210b2847c6e308a21382846c10d0269422e28e9089901e21c64398870a10f0d9c80150858db206ac196508386da1ba4840c61f0e7941fe288836d0dd61cf2830c52d20c217aa83ec47d0286057a83dc555047d41e62bb8061075d41de1339075847a0214839c7bd0ef322e43bc50718c4a194a837c7570e2141b644787bea0d708a4136823ea0d3214c464879aa0cf09b411e5065806a048c06850638eca2052830c88b116e21da82fc6f908f61a12827c229007e413a82ec63b20b716e42f350598b760a9c2f350578662081282ac3970bd6414e40c888f9156223a828c1d5025e03ca3b6c76d114e1a12827c2a9048120b641688b7102941362ae804508fa0e6a825c64b0c921cf2824c475028a057a823c55f0481411610781e90a361ebc4648868a087057c820c7c10f2b225c3ca503f81aa40f641688b70efd40ee0b5868f032a1aec81cc7a110e622ca81bc6230ca540d631282d8a0670d9c0b4869105ea1b1635d87ef119222b235fc6df09c1195e05980f28bdb1afc362873c8bd315f413982f700de0982291c5ed0a4617a2328c6510e4a195a818c5b90bd540ae2938596800f001c002902aa05f1f9c45b88a4885b18bc216502d86e20b5a80fc071006100260048003203d40ae33082e48f97145421647758eea1f2a414c867105140a64648898904322dc41647658eca2082813c821116e2202785c5bb0b723c2a3e7c8b70f9d4096411882ea03b16ec80e484b8eda212a811c009000240862b883ac910716643b3c76711051fa63b687e890471d9c411501f8b720f8280ec88b0bd5406e1f087710fa140662f58833905a22dc44542d386e20b4a3b8c77110651f1e45b87c6a02f21bc3c6c89f0f1906060be8181006105de0bf817b006105d60bb81750061405607d812aa027194c2b18654a02301cc130500f8a220f9c21641e783ce078c368832f0e0240363fc88c911750de61b18378a017033409350099d520aa47b650079d3a3c7c1538f08a00b0aa4760423d845208f2749c06b00de0812723d0051c8e00d401c8e929c8f4014728803f1c8d401601b803d00863922801c21b06ed) (ReplayFast.packedGroup 6 0x3b40ed51778e9e45dc85d52358b5e444a911c0cd244548ce16982d90c520a72918c5fb240148be2b0922d808e48ae1c99229847e489e3e2881ea44b405c28f522381f609f409490c324431f6c3c5521f86f21e840ca521d89f246b290dc6eb09c9486604b909aa35b083c21c80cd217646b443781e30f1a04a290bc69902e6125290ac5ff0ca1484e36881a306ca13e43a2820f10d221ac3fc909d114e0cbc19681cd039e1c0437f9077014216ec33081430bce222c3e7813b10ee0a2417286970c3221ea908c4392115468e30791a2a41f03ec8dac379236a04a2906c10b0271482e30891b911461912904c79f0321481e0de84e2a40b42743d852038bfe48062d78650a3ff1c04462c7ad118947f604b8134a3f716bc87651f9821e04e28fbc1ab0db20cba8fac267024d47ce0d584caa3e3025489551ef8766152a8f6c06704bd47ae0308577072e418c1d651e98c46043c81b813707fa1f2a8f3c2a51e7947968bb851ca3c715f412f51e1a36a0de28efc16b032947760d984e2a3b7183c20f51d983ee04ca8ebc1a509e6475636784caa3a70f9c27151d18ab60aa482791cfa0da17aa8d6c20f2359473610e81daa3970fac06051c987ce10b28c9c6d1119e184413e88990fb61fe48c982c4a38f03a409b41e78da21c040f388bb0fb60b128e2c8a10c8d470e1f391c1837a1bac27151bf876210aa8dec15703991e8e3d18864a377083c28e51b9841a46de3a88378a36b1e3c40751b3821a40b2158c37905621f6440651b18c021c428d7c1c71dc946b685d91aba13e073a8d4c5fb206d469e43887e2a34b04348c4508b8ea6422c1bc51a381fa107a8d0c89d0c8d467e0d181cea33b449c343519b8dbe138a8ccc71306f1228e40888a2a32f1d8c40a5195a316147a3d0c7a1101d464e0f1832ea32306943678f2ea31f183c323518d8a3a462e43888a0a313189481651878c5e40b28c2c61b058d455609591550c8d460e3c687a8a303212c40d517f912e1daa8bec6cf099145ee42b8492a2f3146c8bbc70122eb229c4355173a17645c680b812aa2df09ac78e516d8cbe3c6283dc16b20f545ae07481daa2d30e5c8b3c81d0f6d45963e987b8a2c721ec434516187760f428afc06300ca08128aec76f0f6d456e2b185b2a2b307a443f5157825219148aac7911145454e311842ea2a3007c04d514f8aba44a2891c8970a5944862b190faa227188c32650f781fa04aa876c6230ca943a6788855d1e4143363a290bd89f2146a85bc4711db142ae0b59044a14f17fc8385087808a44a2840c62505a941f640188748e07229c381507b8f3e065283bc6ff0aae1c023d3c20f0f4d417e11890f6a0ab0dc48905051845a43b2823c38120a90b5e11882d6a0431a3c8894575845615d280dc23121d140561c090aaa01700e483b48d38462448a468c74b0a35233e3a190bc919b155c82f48cb8416402a36ec6dd21012326056901a8eeb0da43ba437786c60dda1cdc381073522fe1c090a6917b011486647e78b821f9a45cc2a7216d22de3af865291630e0c81048ab8086411a44fc22920f521ce3a9908690cf01248284863808a41f2170c22f05c108e61148238858b0da4162428b845a0a2a144c22d05110f961c283e49027085c80a43af87060eba17ac36705e909461158250849f08ac12742c786d20b1a160c36905810f861c283e086570d9419542c986d20b22161c369058508fe114823e847708a411d424184520902173c22f05cd0b8e11782e286eb0d8c1ba439787020e5a1c9c3810725112e1c3844a875b0e0c1d647b390261eca408c8131021200e40988028fef204c3fb47e590261f923d1c8130f451e46409879083d321cc0f447ab90e61eaa41dc8731075201643988628f1f21cc3c747a190e61e82009c80500251f1640287c48f1320143c4477d900a1df23f6c8050fd91dbe433876e908b219c422478790ce1e1a426c8671099227644f889c9073227c41c47e1913e1f823ecc89f0fb12146458885090af22c442b48a7917e22f2430c8bf10c11fee45f87fa8faf22fc3eb487b919221ea3b9c8c90ee5217e464885e90a723244294837919220da3fcc8c90ff11fbe46487ee912f225c45348439156210a418c8ab10611e0e45587828c3b22e430e48419172210243bc8b710ed1d8e45b8762909322dc424471f919e1c7a463c8d30e3d2256465871e90ff234438f487d919a1c7a43dc8c70e3d187644a861c8a5b21ec296487990f214b243bc8770a591ee643f852c8f6f21f429641e98f6e07a23dac7b503d11ece3dc81e88f5f1ecc0f447738f5e07a2009c77300251dbe3b780128ed71dac00947698ed2004a3b1c76300250cb61b2832c865f0d9419743df870a0f7a1f1c38507c50f761c283dc889b0e1c2264f5384363d4a35fc5110d7d438e11890e2a1df08cc87750bb843242ea8a6c7532005430611190c0a09b0e04826504f8ab6413a842c365210941e61c19078a11f1444847503586e240d216ac37105a90b6e1b882da88631454218429784660a5a14dc23305350a66119829889bb144426e43f1871a0fc2215c515085510a628a8428885f145421742fb86de0bea22fc38f08bd0cde1b6833684c308c4130425d84620972131c23104c50a76119829c88cf0e3c2334461871e118212dc23104b5128628984a0853f08cc14f43bb8716)) (q (ReplayFast.packedGroup 6 0x4ef6266845ea77711f476a53b5808e4ed411f53b980b2021a9dbc27126c94ed63de876726dd4ece05080d0a7634e741b783710ad615c413180671ac11cc6398836d0e760dbc1b882a1276214e42ea8263003e0a5a9d8c36d06e20a8415282991b9d4ebe2e980bf053d2136426844aa75b00e444f5369a6d223329d5d2670b2d4ea62dd8876a4c317041f047f5a4c21fd26cbce33038e365a9d3c1231be54e960a2865f0895212e4258826a4d31554934889ea7471db43e053a18abe08fa9cfc10703d1213642687c2a73b0dbc1b8939b8b0a01cc13153998a72007c13153978ab609048369030a72b1eec3e187bf10421e1c44783e101a210dc2f3538d8ac2011c9c65393a50e07329c8d28304814e3e05685c107c54e369bc8240a71707043778360a7130d6c1ae8bd0a70f1d04819423984724e163c180d0a7070db41b89374a7030db41b89252a6ff028406a47838f061efa9bed379047d4dee44f93798f864dde40e8396a26344c499a537581660a5a9b9c571075f01641d7537180860574820823ea6df15c486b536d8cd60524225536b84821a0c9b4c8970f814d9e3308682a6cb0dbc1b8936380ce096a9b0c6110c894d7e1b286d110f54d763f78806a6b71d448dac21723694d66023839326af489c11e5355846608c416a535388b612829a8c6d10e014aae018911d25554d3e0f787caa69b175c329534b8f2605729a4c5d7081549be083926e817302e4057840aa5a3086407e92d10a3d4d1e0439073a0e608fa80fc2052626407a9a2c58907a14d0e0de86eb09c14b1e3a292c6a68304240858030a67f4784465533d83461b44196533b8d4e0bea99cc74509d61472942c219086a4a1299bc39d09154cd634c817305e94c3613e9254a1830434860930d21354cce27c874502d21e9a998c4f9039d4cbe0b5868f09254cb63f887fca6571f143dc532989f2316a90cc5610731430617e9219218202cc0868339069a48cc14e853921c6426a993c20f034a13b48d5d1ab0a354ac610792b0a64b05a434882f4a6473af41548f1ca6434c8465884ed17bd4c8627584f917b1463e2c9918ea63f060c250531d89d62dc298dc6cf23c94c6610a8194a00b3c848028fc6a62f1a3c35b531582d24c3a989c14d02960812988cb8909ee2d9a987c74b2477085491d530da05a0b4c316830f05fa438a985c36d03620812735c1170c4639aa984c1b307da138a983c50b01da0e9420853058e421b9437490130a954c0e692843516a9341e21a8d06a60307dc1d38425092210f426f52ff8e9e178436784eb0e014a4e14d862725254bf607481349a57086c403837496c34bf45b084351a554bf621c843316994bee3178119085d4bbe9778cb2a5f30a8c6d052f78546396a8e5c113239547de13e91f6a5eb086c13e86d903560dd4979c32f0ff62022978c0b325d94bbe21c8b14a5db172414d52eba1460b128f9c6d923e5490628192408fb309f415787d50fb21f6c40682c50e2e0de2974c21721861d443ed880706f14b9e0668e9ca563068c36c84ed065e4ac40e751ef873a142436f83e723a646c426e840703ee11442f991ef085549e643d9278a4e71d0c10c843909ea49ca972c0fd041610d4971d259202f405c09452e1822a095c16c47b58f6a04a2912c219244a04aa96fc04901e54b7602b8250a57f18bc95f52db85a64b660fe82faa5af174414e52d583c20cba969c6cf0e014b2627a92c8a5a3107c967c83910dd4b360b581e8a59713d410a92c6a593433c8ba90baa58f146c8ba86fea58b119c24541e784fa079a8f2c74523c94b0e88e82d8a5830e3c1c684dea57f046416c52bd83ca04aa95dc42d21b2461a95cc3ef0376138a95ac3e725694abe9578194a56f06dc10252b58e421c94959c4e303ee1f2a462c8c5039d4ac63d58800a3ff068c36891ff039d4abe3cf87aea55b154c1cb52ab851a40b2954c1a509914a9e0fb84e28ee3108420f85710ee20f8a8c3c119230d4a963c4881ea5470a2c02b92a18ede1f4294fc767102d4a7605f829aa537457c04d5299a2ea146a94bc1f702714a563cf880b06f14a4e2e987caa3a71b7c8e95291876a10aa89fc20f02ae44fc880508b8436422a903c29b052e174c9034e8b90ae21b2735c3b5085d397e7458e5f04d239aa947d0d9080d072e0ab81caa51b2184435528b887e1312944c379039e4a1e3d5880ea50b03f40945283a44e0e628abc0fd22ad4a063ab85fd20e149fe2d78623249d49f642988690a3d1dae0b3816505ca1fa43b541ad835a06bc018527b82d206523dac78d0f6949e644c8644a27f44fc0cb526b8c2203ec41e88370f221f9444c926aa4ef184407d886910de1f6c3c6889d24d7430c9358128a4eb1e244495273a4ae42ea938c6a10e7949be30d841ea4db186c162526b854e1912934c59924cf1d9c3de52658f76198443b5263901e4986438851e8ee31dc43db525f8ec61eec120525d8416484c92c525b81f604a292cc4f90e8a147292bc86f113a1e3443487db01f61844848877504d604aa92ac1a30da20cba929c5c905314926312810d0caa492409c52518e8e4932927c75f0ca949361bc87012497229c404524984ea40d2923c7572351491613e832ea487452c1f381170226137c22980308f031d9c3c052418dbe48fe0d991d2a47b4654322523b8a3e48e689f8194a46f) (q (ReplayFast.packedGroup 6 0xe9c1e8540b8a2614546e6911f1c5150262e48606a80f1d3c91e518ba3161912a02c555007e0902715c4b91c55500e3b38594a76f0e549db881ea80322bc43e53ff80c215dc1d650af88c24384010853b215d4ff64189018a7f708549fcc74b0a364fde88186baa7eb198434253f3902a0e4a81fc0570ec50f8e81f83e2a7e31db440d53ef886634ca9f3d3e702b91e1606a87850f2a05829f6c54108cd301e2888c0709da34da823c559208d4fae288851527d302fc2e983f0a7cf1e5440d8394a7cb048c57053e3803e03ca082c101020a1d8a9f0c8af0d7544960ae8bb3a24a1a125b6cb6d09da13e45d953df8aba3d52936c10724d94f769e7851ca5d7041c30d92eaa7b71ce4393864ea34346841bc53d98e9e10e485d93cfa316191a9e5c751200546868d0880ca497492c37f5157903e1df48ab93b8a76f1e640af5157902e1d9c40f877d102a1d942b88d5321a601642cb80850c1e08448ab4c01980e22962758c00800f157445288a9027620740038398a49b1d1c367924c9b1316e42ac8d88a63b13d433d88d122061ada5b6d31d16d942ce0a1866102ba42cc17353b1a53e165a8ecc1eb23b14e9e192829ca72b01841275391855222aa9c5c6670cd60cb29bec0a30b724e529bdc6df09b94de614d853904bd4d5e2a78d6d24ce08f298fc1870969473e8e782e681a3028c068528383360664102518183661392426c26d0cbe052442693aca033028c80c50d38ae201641d650198b720f821c8c5710721212e226884b1161383e2dd82a721a535fe2b992dc9abb15c42cc4ce98d524c7a141c0a30b7240641f04281a3020e62125c047243109266bd8da11bca1584023824908d200241418d9319d2092c7078d7f050133a67038143057200243308ce904d2099c6ff8d7f1aad0a0e2348e030506158402392831aba0902124c2491bc94d1e2af8661047e48ae17291cf82761eea674c0430abe33a411f42499b4209246bd4ddf86ee1dcc4034d67a39e08fa124c2491b2611f47034d5b841a4a22124c2490506373a674c36d06d61f0c3e08797112e057c9c5868485070acc9c142498492377a140cd5b04ce48aa125c5611acd09266c98e07028615840238381001208ac1b683710cc24a0c455823f054233a4124824b048a32f4140828322b933a61b6836f06e233a465c827d18f538ae0a48e2aa06315840238240a04b0a9471cc5611c67011c9c84e2b8cd6113270ed39f10fd38662b08047072d38562dd85ea9be7204445a4ded85ce1fb43dc4de98e9a1adc45a8dd790220de26eac74d06f1016e11580a500b6004a6dcc4b90899365e3b187929b130e6482985e69b0f015c13393469b07011c9be4d7f84ee0dbc1b5819d0d920c8a6bbc0572799359e023800904d24a0c44f47a38f4606526b0c2a90479354e2b880590b2e021421b83ac9a9b41b42f3439180b24f82004cda11a9a15540048d610722354c1fb840127b6359c11e87bf0f7a223c3b38d771ada38ac71990310df238e26bbcd6127ba354e6dc939d1ace354c6f44d679a9a36846dc826504da359a6a9cd4d1aa60e440048da10aaa08f43de87671be635b62b88d638c76165a6a9ce031af635841fa83ff072200246d08d4d0aaa36e46a9936504ca08f43dd87c310421e1c6b18dcf26fe365c0508db9273a37a46c18dec9ac736e415a93989aa70e440048da11a9a15541b683711aae09b49d3823d0f861e1c9d980d11aa602749e54d53872200246d08d4d0aaa36e49ce8d771baa354c6eb805904da048c83a4391872235826aec2a51b9d1cc604290dd0b2d0e461c88da11b7235b43988d5c9ac335846b18d7b1adb36e415093991b420a8c6e74d63801236846a68555048200246d08d4d0aaa1f0c40e83971bc935866f28d61001236846a685551ac609b49ab90249ac735840048da11a9a15546dc8d63047a09946b3d3651aad358e6d08d4d0aaa4de26b0c0091b7237946b0936504ca36846a6855526f535860048de51b720a849cc8da11a9a15549ce8397102a20846bf8d611aa60a946b683fd1ac6359c0568d838b8210541f04d7f903e1f140048da11a9a3526136889e80133684023803f001235746a48de49abb36e415093991b4235dc15293ce9a9336840238db90e63100c1fb8731279d00266d08039007e011c6a685551b7200246a4882b0f8a08ec1329365276e100c6ae4d499b7235346d08039276200fc0238001273a352470a8d7f07fa38649f08e1c9a9336e46a68da100724ec401f8001273a100c1fa8d831b124f846c340099b7235346d08039276200fc023855500124d94132823b0f7a1d9c6bd93d927bd00266d08039007e011c6a68db9273a35746a48d611ada0fdc6b380091ac54ede9db8d48a7c310541d650259b4200e41cb502387ee0f42004c4150012409481153df9bca4f762018e02a7b736e49ce8de8a7b3153c2cb863b1be54f5e2b88596a4eb035493a9030a7ab40941f053d38fa21e1c9bf53d1882a23226a6cd4d1bfd4f3e6dc82a1273237947018dcf08060a8c6bd4d4d879237946d0856106de36e41b890db04ea3534132937c9a9b011c01d8d4ca79b00ec1cc90a901094f2e2e4829ea7934de411e53c790521eda413c76d104d4e661b6836f06e20a649cc8296a78b1dec9dc53c38fe21eba41cc83910b14f0681c8190a77f206c33088970d05) (ReplayFast.packedGroup 6 0x1424388545da626119aa2dd3f70a3d4f8634886ba81af21b434893e081a7035c00180d2a8b305143b154578076515a64ec4351939515e04290a9117d5006a0086ba913722bc44d5455821a0b4a320c86f113a1902a29c2cd0c615146086944f843e04e26cbcd9702bd5136022847d289719848a7544982d648eaa23d0d908155116330814305cd4ec69d88396a88715cc2cb544182be004406a543f8286359299fc217267d4aae9aa92aaa60b1cb49825051854e41426d6c4e91b5920ae01f882a8b1f011c2c74d638a9e358aa1ec041072d4c763a0931ca63713ac98d53598ac24d62968c43525a14ed62a993b4a6474c8c7e15331841e4cc2965c7452595482e3a8920aa41f085c907501ba6ca406a721c5791c85254e10789529b8b08646e24daf89da36ba6b0c03f1ac150e6021823e9a3f11bc68f51378aa644da6b6c54f1ad941762a7905ca7130d449c4539f86d24e7a91bc50b246d46c628491b0a4230864908519189e24642878c4f121e150de3a59032a7230a9c9c850678072419a6bfc26b1afd4d4e3509352a613141498453e5841a0dda92cc20f24b1474e28191d2a47f141491f50d1870243423f3c22d0fcd22ae11488aaa5e30adc9784dc9821e454a007c00f1b914f6e1878360a75b07ac0fb8136836306c419b53a98aa622fa719c56108f238ca9c8c0a10b760a229bbc55d07314b3e1f5811308554ade2bc857b0e7945de27c9176889f140422752898d220bca93ec0b3015e40b2898c51d259e1082227c44f216944a63288403026942d60d984e0a0d71ccc39686712211405e3719016a08707d40f681daa02f06cc22b850509c1172e2e583f09c87170c2b1854a9c7b142c28284649c6b01b41024e2f828621e26edc573049d373600482671aad372e28a810f0409371e109819092a713b428d495192a2254c2a546278c4e152a6e2c0fb0872405c85d4dc3841e1d4c9444dc181fa10dc30784209b7f02cc14e4dbd8e4a1cb43884db98a224ada6dac60f27b136be0d28d9c96b72d242198b5a9b5b442c94685189b57083c0e64da7843210d499c4d9d841e073a6cdc20d233d35d63a593169ad720448a64d699c624fac6ed4d658cc20b926a8c74b042a49f49974d1f828a36e2677c145028638325a5d02d04bd29de0e388798086410c11f482b85524d5a411cc490866315a39ac433177d1a0e42988ac87b71d2c99341ff9a4610d45a9400f9b2a373400783d907b636fc6b285530732206c44b81ff1b8a35a432f8f550d06061ca1b400f801e372c1ec943507b636fc6b285530732205439a8dc703fe37146e6865f10463704410813b0e72080c2028d751b86028c20a83e10b6a17046da82b510560b6414c482b9ad20c941738dbc801f07fc6e283d9286a0f6c6df8d650aa60e6440a87351b8e373432f88231b821d941c18e170b7221dc0078b4b1161208ea1a83831c2e4fac1fc8db52752372a39ac3db03fe12e6273848a87b70e740ff8dc51ad20f64a1a85110a2a0f2c6a88dc3006e1cd46e0841507b634842a784b91b960ffc6e347359b86354410181f303f60fcc1fb8dc703b635d409981c727c90f6e02c83831c2e144c2888515082a29dc68f8d2121a61114415882300260f6c43c41ff87b250d40ff85130e6a144428a843d05f635ac6df84871b8643842308541004e0fc46e084151a3e33bc34c81732262124a6b5c5131ad20f642a98d651ad643846e6865922523d54356931e9ad70e6440d8897103e1e646de84851b8e373433094389ad3050c6de4d65808e36725a5c4151b851de611488ab216a1f9a1ecc7791bce2d2c02185550ef211a4a1a8e170a26144428a847d1b36373423090e11c2604f401380210a7619642a083f11c62352c17282e904c209949da86ad096a0f6404c8d7087b31554114838300b241ac3dd87650ec621dc1ec90d29a974ddc3f54b4b8ef2369c23e8db28ef30f2ca1a820303e614542c48d6b08020fcc72383ff27b604cc6a587791ae636ac6d88b4b1b59352e7238d4f1a9635946b88d6f1ad208a42aa82a926fa4e423bcc55504da36bc9dc87790f7a41aa6d7c26d0aaa11a470b8187047e1ef43b394370b3135ae6b58daf1c8611d471e4daf88f611bc7204d6b88d2144c288851508c24384013854107e235ac23d8db31ae238c49d68e3a9ad736bc6b58e351c5e4eb61368415275a434ca1dc8290f852d2e09184150c762d2aa1cc86309f21a12857c5130a2242baa1bc6ad21c950d6a1a8deaa7574eac11f54358a2a144c88f8dbaa817197c2a9804508e644a29d3c13b045e21dc17385b5274d385e2b8940b1c2e0ef46f55415860612d2a05c5710ae63654a0a847d281550562b8857328163654022858f282948a60228399102a04ec0a182e5264a3d522c7c5210a5244a41cc858f245150ce021815ca8632064a17c88f0bc950b60239128a85709b49d654158a261454a0a542981660a6a694cd2109ea34a2a13c20303e604e2a12c8810eca41e29d4c22d0a9e4ea2a0fd41f1821508e21a8ca0a53f4a7c86b500b80ae402aa10c44522b9507e2768d40a83b0524173541b882a4ffaa01d403102d506620a888b10424062833c55520cd505e2e4829ca82b15cc2b88d9d223e36a2a09d0f5183150468448f529a6b34d42768c04a81f10d407e92249c2f144c28a85730ae236fc88f8e16a81b)))) (q (q (ReplayFast.packedGroup 6 0x56c61a292329ddf3bec2388eee9a332e8468c8bf4ab5f06942768daaab4b569408686bd0c0218142e18097026a100c06e95ab2b5b0d141399232ab5718bc316872d0e660f441c590d5068a19c46df8497294556a69898670ab4f13b487a55a58bf6170c04b95a52ad618c2ad2c09705fe04d41fe810f08560ed4aac83c304f14d1e0a19346ab471d4432250b7a16e3b82886c7db058d1fce886851a85870bd43f982c29137226c32155a1807e49a2acfc7510c8556761f3842aab371d4432188a3236d56661e8857f096952ce06e94b28f070a8c3c15597874e10f4146559589c6119a146c68f091d036e14680db057555ce075840aa9631b3c0d284f3099141f692c907d24a915fe2bf94b0853f1cec39c85cd053e55cc05b820489ff13fc3884df38cf613d496346b99be61ae2ac9c5ff2add56460308250ab1f16249f0558d89da2d7a8dec4fb237942f63a090bcaa97552c92a558b8f3222223f9c7e10fe556262eb91feab0f084c1048adc97e713ac5f955858436147aa2dc74b0d1e516aac1c1d5044956063489488a79315849e4541d8cc25072a79c72d0e6653ca164c10705914a6627c9298aae702ecab9557f8a7e1514318551f8716547aabec49707a155ee2bf83baaa3f0e34a8f9579821e10aaa44c74d291155de0858074aaeb00841dd5075807241d267bc68f0d2233da5b4c21b041e08545b455738b9a0a7aa88c74f2a2104c60f68130aae3042c0bf8074aad314bcab44d1982ae343a5fbcbf709da3462a90c1ed2a4155be11982baaadb03ac09a556b8af2160413c55698a6218c2ab3c55928ad559639687330a8e19c422a8030aa3f14f4a8f55598e761cb439c87252ab1558e39d8739016302c40578204809b013407954b78e761ce416682cf296d415e39d87392a8e53d482b5561802a005c08d555f8b9a0a6aaaec3d109520eeaaadc0bb0409556686f8262a2f721b421e917aaaaf03a410f952aaaab1214835529783d64a5aaa9c23314ce523451d55518b125352aa7c15709f61d14a88552983da54a2aa6c3cf0ca1552e8069350a8c7518c4a95543837a550aaa4c4ed034a4112a68c4f929a24cc2615c4eb1855551e2e68298a53b173494e4115803e0454919554580ca06129e0c7410412055c33d93c0aa8713f484755418796101a888c157222154fe87583d0aa7b08cc11892daaa731ccc0c1953b19d20e2ca9c553b8e660e3ca9cd0d504620beaa9bc245266954d606e8136aa67115c3385531843210d428f552f880a1942a96c53b0a8218c2a54c20906f2202c407879f0f5652a29e0c1690d224f02a53d4c717a91ebea5387aeaa574eb40ed552983fa04daa93c72d0e665476a8e82faaa4b419ca1d9372aa4717ec328552183fa04e2a8fc5430c6154760fa8336aa3711441f384dcaa33085498e55178b86181aa8ac57f07a1544e2e69428a207440c35c55118412146c436886b0f3e4274a54d4a90321543e9af86d111761bfaa86c5790b65189e3158626aa171d0433d86b6aa1306f41b055078d2e1ee2a82c405026927a649c893b0a95279e4f389e90a95450610a81572282440235ec2330462515235cc6bd0e2a1ae2a78d4f11999540e07495018366076aa7fc11b040953f61078adca9f7140c27154f980e60f42a7bc09502694ac613e92b0a9eb02dc14d54f389ca07d42505069a0d24c62a78cccb0cf63312381c74104261c0c1bb54ef82d6524aa76d30d03461fec3d854b9a97209e2195c6d1065553ae2858410a81b01dca065299a5324d42a74c7452475539e2d394dca9cb169c3285145a3da4512a71c215263a19ec38c92caa9c306cc28284e28a0f141c8ee53c1a7821adaa6fc74b0a3d53762fc8650a9b7060c17d54d982e6124aa34d4692465535e0409314a9ab01dc13c510fa21e1472a69c43908662c2aa68d09f0a35533e3a58c66a99b01a42155395a8ee4e528e3c21f238d532e3a284f50a3553268348194a98f13e487a54c582d248ea944c1692511530e107919ea9832dbc9938bb0a97f1a3c24a54bd8e9e147aa5dc74f0a2d448e8918684a973447c1e847f58fea4c92a5bd46d040952d62b89268a1bb016486e93d6a96703940bb46418e9e190428f54b1876218c2381c703101152be3bd8084a95b22043e39394a957011c11f53c9808e4f22738c039008e39c29cac57727291b1636293348f0700fc9d98783047923160d288c525a5473e01c805720e741cc04241978cc2473a0c9c19703be064aa54c1e10399529e3f89288a94b11f471c54a3a23e429416954a1817e102aa4fc74d292552762738410a9372bf42198af6a9334134a4bc143292b3ffc6b254938426487aa3cc0b128f152460ec8406a91f140c388548d837a0cda854c07304bd02268548088a8eb01bca3a548b80ae515aa34c11128d14d763a6821326b9341621a8d04a9130de46f986baa90f1a4498e546d83ee51b41695485a4c6310aa41c77701095206348816922b151fe033806505f551f63a582150a3d4f8e00a93e2a8f70e7c2b4547983a203caa3bc7c9105241e2a38d47128a951d617b8260a8e7086c9315471866248caa37c05927994d76992935d06f1397601b8e5ca8db0cc405d9232a8d7084c931546981660b4aa33d1410a3d04c60fe8130a4c71d4c931914ca1bb4374042546580b2515aa31c6d922c5518601380f2a8bf) (ReplayFast.packedGroup 6 0x3e647c68269276951c60f5812f2ac61cec096873928e208128c5c23b03d604b40978351079602341e28579033a0c8c1a28f5b03ea05ec0c184b506b607ac096872d28d20ff4abc952d0e1e565424545798092067439687390e4a08c480d858128ea5664ab183030e1e18042bc838f091657827adc3230e660bea783c74f231652ea730ce611e0e09b41338f5aa2cb160412e47e78b8245943f3518d8e9e463432255e18646577e67484b4abbb0c8ca6d84b4a8a71604a2955db8aaa016483954a982ae52a2ae6c2cd2b59571680382a5201156a67e195a39d0209b478f55158866306aa42c497029d0b0e12282c2a4c349848db544ba80e5212930c8a32b453a3e05692609cdb099c0424e619cda39841348e8ea33b1cec39c931308c5465e74e8f111e1e3b1479088bd1e3507ae0f58134a2bb10cc5e9504796ca2f145df82150866501a753cea104ce3a9a7e8c4e917853d5e23b914e9e6746741cb4e4f80c24572725ce4b04d2393a74ccea104d63a62783cf3304d63c1a79ccca70866326272cc55d1e71163e36483d083d703aca2581eb0ca20f247ab81eb289619442d5823b2a420d443129513023a36f41fd86ef0e663a1417d83230786061c2c791972bba411c7e8847d0cc239647c094e5854a3d728cbce5b1ce240522c7c58f1ce93d5e11d81eb2896539431295130dde1cb43928f572b32196402887111d0a0fec7e88e5b1e223c3c7628f151e1222fc1c0803b045e050c05691969fa33f44aee904708fa1a1444b881b1c313f467af8ed91f223e4c7e882a52b9a22aaa25c5fb03d703ac0f550ff828a11cc7aa4e878076512a72cce591cbf38e473a4e599c72163a6c4c55f1f8d15e639d872d0e721ccc01895a921a907ae0f5872d0e4a15e468cc4010e2115e668c823b1b1215e47434d899a3208ec0f595c901d20374ae283fb1cb20d44273811d2bb6544c72f8e852a2a43fc7418e811cb639d47378e531cf218ec6c455db868a04349194e5984761604ad28e58a04b3a048128e5aab8b07ac6de4f378ab2154c79b4fe38aaa156c2b08fe2ab6304348a255998b02097a87fce8522de163c78290ff0c7655a67e3847d1dcd473e023944a8b1f3c4482f8f4083d7100c0f5858ea1d31d94a0d4e8d84d249a268fc03b229d163e39d92972a4204e46e5810d2a3e473a0f5ce8d080a0ff420185c30476047439681eb03da088c11084e321d2547c8e79579078615fc3998d1f05f63a14a8a83230d5a12b422f86590b1e39f472d8e751d06394c023847b229d163e742916f0b1e3c6c7628f111e4211e401b914e8b1f417c01c92691e823d2c7678f5108f2163a68fce852a2a4cdc68f86ad2b31545673f8f1d20be3d328e7c5c32a5a18c4abf8e432a2943a60f780dd2b613a3620180dd2b4a160468c823b1cb33a34854862f1cb13a362c083d11d0f1b242d94e85a1d2157c2b08f929cb31604118872d0e660e2ca5190d51caf125c3384d1986b6346272ace851caa395c2388e589d0b3a1423e84731d193a1674384751d093cc62398f30a1ff2f0487f8c3ea0bf099c8e74d19873e576c30087250e5a1c4482f820704423464ab483fb2af134662b485890a620d146df87250e5a1c44273835d06a2153437782bd0c5e0fecae48d191e2e3c4c7628f111e2a3c8420a847d21ea340268cd5c5008e5774823847d0732207c40d87c5112e090434386852ba2196ca448d1908663402823c0471dce3b7476b85b9208d57760238fc71ede16ec823c2a5208d576e30083c30ad140968128e74abb30a9476b55c59f223e1c7c98f5f2b8a3b626bbd16f1cfe35dc72d516fabb245bc78055d984da099c7a6546f9e2651bc7884f25a1f211d423e8f8a9a3f347c6bb8e5b04d63c026bbc26d04d2398a68fcd1f1cb63c047888f251aed347e68f95d7808e00e473a4d1f847e49a43dd85290ae621247a28ecf1e96347c7a455d58cbe1a12416c82d07c13c8e7918ec708ea3caaae9ce811cb60a9473755ab84ce56aa6c4c043054a11f46c45025a04a39baae8cfb1054a3d927ecc5930d71397e72f8fd8ab9f09b483951179f1e38e478e505faa424a5c39d81391b960434ab44f578e761cb439c8733222e417a796c9a91346446c4ae4f05a1ea310a72fce5f1e5a09ac1368f049e5b3cb41338f56ab5b17341a28298ab57015ca7c423b86b608eaad2c2cd2abd55ae2dc8f62a9f3156c839c03920e5022645f803b011108ee04b823b026951967888eb104723d7a11dc09704753c0e022847d229d39c602c80571e8508eead280dd04761af408695ad0c5236f420085692b5508eead2951329f209ccad294f92ad60994377811d1b7a10041fd85af07865194abc86310b6a39c42ad823a9ce33c447818e5a84775734ae5823b054a39c2ae6c7c30f7e20744478e190bd60a947af54659f223e747408f1f0ac25192a7ccdbd04f2100417f94f92ab108e605082a30471572e2ad823ea44f15647f34d4980764ea49138d489e07156401d88bf2ace207c02c80570f8a08fc78155c98e5a1c94a2f55c79e2e0aa475b55c5854a1de2ae1cf1d1ed60a947e155c19ebe0a94788548b9e260a947b04fd99f1239ec7ec948b1e8d56fe3a793ceab7b1f6c93655bb8346356aadcc1a322211ffe3ff87e124d91ae63a686b906f156de39d87392b6b4c4c2304c7d8d1e31f2ad9c27d24d9)) (q (ReplayFast.packedGroup 6 0x10fc24984c910ab218442a462d86e218b439e562da21219528d5c20f2355587628192b8837706ecb0e560180925802b0dc3e70852586c3e55617ac2e10bab15c593222d58a61f383b1254d589e1f392b2ac4b0f9c2035623840210bab10c5ab0ca9587e1f38428ac3b06dc018561b83ee10942725619885210ac399961783fa1282b0ac6df09c94a9e214842b0e5a4a9a9bed37d209d486e0de921aac27140c26e56118f8a572a373c6e30dce152ab07c6230f955836087842eac1715ec350854aac13125c22f56078f8a50aab02c5270bc9580e420882e85c719841715601816a00c2affc0850efa211a145c7cf01520a2c0d38762abfb19ac17255fba97a3a2c24a55f989f24842aa3c74f0a391f9e11687e68f5f050409f81430f5d4e8eaa393af0f951a7e1b7869f0e7940ee108808120751696312815a8b3f16942cf854a9d273a4c131423fa74608fa96bc33325ad57ce31290352be60b529b5c55f26d5044600f811104c240d2afbc66f0cda1cf2afac6a10e7a19bc25055f382220a72af8c57d04c14036806832e9087210c40c55ef841603340e7551b8dc6546aaf6c5ab0c9957ae3ad9070a30b041c8c2484b8c3609143ba46678ea6086c1bc880b115e1a3c35d880f10e2147caf1816b0f421a3c3a9821b06c610cc31c90f506f2202c403879f10ae21ec6e394bf265e199c25d814500b2212a34ec80b101e215c43894bf2a624f5c81388b08d371a7434d854aabcf085caf355e98d1e1aea81ec0d1207a4062af3d1e10255562eac5815eabcb02043d0d3190f424532af1c16b0d1e1d341bc880b0f3e215c4578dc7265e11d435b54bf82d652faae6c74f2b9957863aa8710abbb0ec497d55cd843210e428f55c983b6030c12455bf8b8e0fc2adcd3550062447403382d8ab5b08c416d5587842e4982abfc38d0712103aab1c21706f154e6021823f208341040ac552d842e1ae2a8fd18b1f1a3f0423e8ee28a5f14bc29c8606a9b710dc9ad54bb8416033446254998b8a181aa38c72d0e42193aa34c5a10b4e1b6aa32c72d0e42194a0b0d26d24de20ec3f1415b8b5a1d6c32a400582c200140ad54558ac614e42e285ed0b654f763a7820f27b946be8d78ebca8a70b34792544b8e9e1d1468e4fd189ee3f42a23cebd28170a8c7b5502189d240829c4c5cd28a53cde2b08f36a44f175c91353538422561a984c6a929b535862ad8d608a0f1b7c28350a98b0a42a2921c17d26a5465e3739308a03f0e2c80f4ded845e37b23b5c1690ed543e69609242a0a756fca5e5009871a55ca803c5e503d7414c1c94007a00e001caa681eaa00f17ec0034f5b9f0a10547c34ebfa00e571480482a31d7d32161348f4e847713440df4007800e36f40f58c8506b608ec1e083f32af108ee0f583cf0475352e63d824518e108ee11d8c850c5e001c1a895ad03d63c9404a8dbd09ce1bbc1e2957907f654a47ad86ad1a964e2487c863b2b8a3d2687a8c92990b0d6c00381eb079e0f2c6de823b0dde1cb439c8725190a1ab418984a7095a0c0c80d834528aa465ca968d4b21f2139c31d8f050a06117ca058f489a973f147c78d4b1dc9465e39687250e72406ca2594470e5a1c9439c9196a8ab001c64281eb0d5a0f2c3779388a8970434a3453899dce3e446a58fc6990b07ac04a8c852a3e0d44abf823b03d63c941918f5b296654a2642c00703d60f3c1e58569078a024404680951b7a139c11d873321820c8c17483452b9212d4aee95e12a72116c11895cd071e00c406e944b2b8a43d46428c8d27123254adc8b86a8973b9c7c08f9129323f1a8cbd01b28a943e67d98f891a963b7a85bcf171c723e22799cbf109da3432798d0d908113c9603395989d9b02f426c81be800f0d440034d838ac2360a764d515184538ce7198f311d9938ce238847d1d91001e30280069a971574022847d1e6515e679290b721f1001e7198d4b095a1ab400381eb0af20f141e783cb232d4ed675e82691d49465e74286ef068a1c3c1ae9547276a465c8c5944b008e0e6440f881b0f8a225c818868728e138ce00381eb0af202441e5819d0476181489d834521b21c3c2044d4b800e07ac2bc9529033a08ec7ad400783d615e4a9493ad078a02341e783cb033a08ec08e872d0e721c94399823120361604acc82e906060b3482a821f0c0a1c3c2e186ef1d0a465c6a5918b1c66122c1c78007007e18042a5865928ca0e5c71c881b0546225c3428f6ea8cb00fc7af8f8f1db2519415181c717ba164c5ed40079d623abc7608661000e1a12719ce85232e170caf0838f1c65512ea258ed89c671bbc300854b0cb2352c8c58e331d2a3b6476b82a31c7138ce021944b072e38cc40d88970d0a51c67b782a31d81512e7af8eb10546071c5ea518ba3163ba423b8ed8a31711ec23c8f929a973df475d8fc11f1a3b8c0a18d65007e352a823cf171f5e09a47a34579847607ac096812f06a20f2c04683c50af20f3c0ce85d70c12462c35684a7095a0c0ca25818502961c3c1ae83fd2af2411aa25c35b03d604bc096918b095a129c356823b06a20f2c04683c50af20f3c0ce85d70c1251c4387835d07fa55e4a96919d208f4ed48238f4928163f147728f7f1e3a3e3c02186611ead502e1348f111e423b14a058f189e933d347a88ecf1e82502c7a4504796d2411ca2584f710454ed67a58fbd1e36) (q (ReplayFast.packedGroup 6 0x47940cf8a690d9613924d2c0c3081512062408441134a369e3ad95ec934b143453a89152d7a296421a850b14c258e45384481ad7a296448a844107120e344bb848108164a0406192e514e91fd62848a60890300ac1c4801d071a03cc2054441934a29b4b5e8a59122a0af46d3874f0432183c21b88e506fe0e241c687f50d5a129c25984ad0a3e48f49688a6512922984436886910de175c03c807d10a220dc3c6889d1b824a1432383a90186028c2a78599253e103c44084e70ec6054c22084808feb1d3c10c860f086e23941bf8a710fea061c2548a650d1e147c968886d10d221bc42b88370f1a37049428059014600d404384af0eee29849cac76302de110424947f594e21d3c10c860f086e0e241c5838d071e2524a3e807900fa21a4437923d25a220dc3c6889d0bae16e46e092850c8e030c05185710a9e103ca10848d19d24e543fa8a26a843252453888e506fe299425a8d5109fa29a42239420ac7319ec7d94da7ad9624524d2d6bd14b229b448a96cd14ea369cb6482652c722692b66d6cd2d9f584c53456cd94da245413296bd14b25b2c4d284af0966298453884e90b2636d2b1cc38907160f442599638ad9729b4b5e8a59086e03f4b6356c994da2454b5e8a59086e03f403b96c7843204acb62c78d10de5732b09c38d071e1b7cb0956c38a0a5acab5ec62f2d795b0651e86cf243629a26d3c0fd086e0864095878d10de42ec6d3925909ce5afe53496b312ed5af61c5838d023210c24d2c915129202044d256bb8b560f42b5cc0f1081d5ade13e9220ad6b188c21456b383664b02910d285244249b2b58c38b071e05a40b596a8ad5f175c20356ad81d25aae1c4838d08115aa65168ce9152d5a9e337845ead4b404495f56a3843a4c2aa80c21d2a015a8600c801703a606fab4fc5090915135e39e84d72d39210e421843aad3b57dc232569b8a060fc28f2c4f9041e4792b4cc0bd07e15a5e26b848aad2b170c2e2873cad2705a498c5691a98e2b52a7fc0b129fd5a3e30185f50a955a36287963cad1743542a585c920595a266018d0f298e34eab43c7210ce103660d6821f040a04dc06c8176ad0b133428756838b8617248d9568198322ee4a638c26993b32745894629a5ae0df439e4295852a18a48d94fe3886a313a79bc43526291afe28186be9e533f8c79b8f290a9e3c9aa9ac2232a6959fe3ad962cacfb0d0c32b566f8b9259bab3dc55d277559e60228396acef198417356758aa615cc9d856738eae19525cfc75d173d59c639187330ca959bea0b8299016e0b62b36c5c9056e181ab35c435174d59a63af9148a99305aca6494bea0d305ac83494beaccf188cabd5665821a0b62b31c10f2c1d59863698860acbf083c276851cacbb172415b8dbeacb71d6c2d59148a9bf0864a6f512f8bf61d5c89748398d1e05ac21b860f01fa107c41c8492acb30d9c348887ea26744cc002529fa53e4ea29e9d3d31c1d595e1d8960cacab01641c387650ec611249b9565384c2436c035902ca78b4f143e156518386049a9e1c16927864a22462c4f311894e8e14b81132745593e151938c9acb04ec1158661028621dc3b1824d1ac959362a08464ac97030c2eb840ca4e3144c938521d8eae17ec90e564985fa0982b21c10d238d586e1fe84e2a9b7030c99852f3886e498296ac7f909f21b440d1925526be4d4483b93310d2a1a5c828521d8b5e193a8d4c1b708a6137a6cdc0c31b3543b61b381690f652eb633c85dd0df52e6e3a381a509e6356a5ccc0fd29b52dae35182fa8997147494684ca959f46e40d192f28ebb0d443ae45198f1a21bc28c475da43a2e64567834d17120d3c5b580cd23522eac5cd8bad0eba2ebc97290ed174948768d48bab173616ac5d651ff8e320cb28d4d2d5173246a45674b9b97322b3c5cd8bab069a2e248d4c34f16d64874b214b9b929a2e64567834f16d60d345c480cd04162e6c5d280fd025225341a78b6b17322b3c105878d10de537a5cdc75f129a2e64567834f16d60d345c480cd04161d2ca6f886f0f1a496c5c991c9206e2ea42eb85fb09da52ec5d7494f84d61aea4a6cb99159e0d3c5b5834d17120334105836b129a253c8d48baf0e8259245d5875f09f210d45d285150c4640dca7386550bae17c42d091ff2976152c5cd8ba90dca57dcb0d5649973210e456751a997322b3c8d48439175546a63ac964923522e92b24cb99086a2b3ab23c52f22b547a611191e8ac8b019c16b4b9985fa2e64b21c351175d4b561a68b8897330c3c1a68b8917322dec189833921822eb45cd8b930d22091496a532da2ca436c32a52d58da209f496a81e303ca0cbc99682f4aab70a5c05b955aa5ab09f436882c10fbe1f743f887fb25aa0bd2b20c611279f1d3cae68439279d58fe3a795cd087249da911c20b2445133e267845ea6fb156c9be419383264a561099294abfb0524afe55e38426578a2d6c5ad0ca158f620495bf082139662a98e58a6fb00fc154937cac7714e429885b2ac7314f429a85b2ac6f14fc29b85b2ab5b08ccad656358ab635346b0469d901622bc42b879f043658bc3a594bf02d657a46ba95e52632154402c869cac6708b405087629c9f08ac727482d905a3862b18c65f0899419e2aa826d20ce499c6ae52c789f2083c963562fab9a4aa684491b689df13bc885486189e24aa238ac7150e26) (ReplayFast.packedGroup 6 0x245407d8219144e371409484ed0f1625dc3ed80f12186274c13e913093db2394061851914da245400e89fb09ce3712472c51914da245400e89fb2156139c6e2843114ea23942818a6891cb245400e851914da289c10c89fb0c22139c8c689ed0e9e42ec93b843127b2153c14188690fb61dd42b990c30b76217c53a88e506fe143483089770da6424a898c34b147942ae48a8a27043200744fd851914da1844abf85d7280d27b648a8a2704321464536874f003a27ec30880fb086229d4472837f09ce463485d93d9226221a443792770a9e15c43ed883710be1e3486191db025602842e0803520c217ac28685030a12222c4bb8a6914c25954b304519886229d41c4838d0bf6102c48a843114ea27b4513850d12ee082c273801d13f603ec0618519025127b62188a7509bb17ec85544b1871a0e3cb0a443189ba12c4218897709ce13ac94044dd89ba175c1c4838d144e27b448a4a27887210d4536802f14b127b6205843111ff03a44bb48bb87120e3c24544dd886225dc45d96b314d213ac26e84b189621d144f6801d13f60da447f915510fd23fe37d88ff14e122ee2588745086225dc4f6801d13f60da445d48ff91fe1a641818a26a2ab21c428b44dd896213745368745086225dc4f6801d13f60da41c4838d005e296421a891501d2102445dc4e70a16298438088c3117621c443d86fb14e20c644a48f07842a532a26ed18309ce455426e801d13f618447835183886225dcb598a6909d6455421896ad12ed13761c5838d086613728aac01d13f6184448a821908724632855c389071a101a7ebca2702d225224f6c38d071e1b44b604431896210c453887410df600744fd8369071a0e3c10784f90a3621a4438887f26be5b02258c01d13f60e2c1c686090c3610a452c44319fae1d144f6843114d21294532801d13f60da4aa4816b096225227ebc01d13f60e2c1c680fb020e245426ed57914b110c64f684a514ca13e43a2801d13f60da41c5838d071e486c27e8a3d09ba4b040d1872d03ee10c452c8107096242ac4a449ed89f2083c3a2838d071e29844f6921b147a068c28d886b213a46f418c894893db298453483db11ff129c53243db89f2083c3a29191251a146a017c38b071a5ad200ec02f003a23fc8608a7513da28f4368897707b629b4b5e8a591fae03ac219907d23ca09ec2eb82ba9faf00bc00e88ff21820d844f6c02f003a23fc8608a7507b629b43a189770a6a150c1c4838d071e486c53481a509e60d044e986070bc24b4c46187ab0816030c6ce49a58bae26921edc8ff003a00bc8608977041e469413d8a75071a0e3cb2d8a71217a21a43fc83db24aa29a490d8a3c87b7083c85e886b114e13e43a28389071a0f6c0618fd6805f23fc00e89ed2c260cfc015854306aa0a748d98739021a48cc1118371005e14f40df820528ea09c409c49edad9e23fc4bb84ed041e27b4b5e8a592217175c2fd8a6d0c1e10cc8c65009812e0f424f6c389071a27b45308ea78a12101a4f6d10b018623fc4bb84f7041e5af452c8389071a101c2818a691b5e427443588d114e2596c53684332a8d265e1c4900891ff590c00e444187120e34074850d081d007622095ed003a23fc4cb49cb81e63afa47fc8ff2d7a0d441a7897b131e10d43a2830f12be272c188893293970204a6249c781fa10dc307859322a9265e220801d132e0d3c4b7499785fa11024b3c34d12cd24ee17c8260803b1104af68ea7069a007218dc73305a9007647f820b2d7a00744eb89ed01fa265c18289c7086a496443a89cb21da0c6c49d49cb871a0e3c0d281a313be486c4e5499791fe00744f689972d7a275c07e820b086a4964437878d02560204188893a803b23fcb5e80cd038200ac00e80f30416139c2a1918315221d1419c829d1482562475f5183819a10d475b510b87120e342054ea786a2110274cce9904da3a9a853d1831b5d072e90281ca91ff23fc49390a711fe249c1a780250056150c29e801d120603cc19c95f3053a3afc38793db2c9123fe1a788fb041e5af448c84e70e9e10cc28e886910d6217c84e88a711fe24ac1a689032216243c1c7838d2436248c97f96c8a2171d3c10784e70346073496a892f0a061424491891d02ae442c47b84ab123d4b562f093509217242c674891e91ff596448783650e9e139c1a788fb041e5af448c84330a3a21ac453909d10e221a430782bd06fe5b3447f830512164b54348892f10fe140c36c8922acb31d3c273834f11f6083cb5e891908661474438860f2d965b3447f83052cb2242ab66c59327b95b2e1c7838d2436248c36796c9867e24bab5fc74b0a2d5aae27b84e911f65acc49155ed88820d3caf656398e961d3c55e55ed888200ac00e96ab069a03ca853c75f214d50864b78ce913014a7e1c6838f26f548f630794069fef3d7475782a31e1d120627c84f512fd1106240862508813f5e9a492d28df70e2c1c786910d1e289c6748a648903110448a96bd14b20e241c684350902101c10c8389071e175c2ff85fb13a629d43a2929f10d6229c91e89772d6629a427586cf0df63f5c7fb84710916298291ec4f924794a7e92c93392d7d4a06b598a6889035af452c8915088210d410c84e70902175c2ff85fb13a629d43a2851d10d6229c91e89770a0a4b4c534523d84321d1428e886b213a0e341c795ef2976))))) (q (q (q (ReplayFast.packedGroup 6 0x1844472962f003923961c5838d071e58644ff44dd87160e3c34786912261072e1278aa507120e340e58abd2c72137455b84e914a221bc44e88f11dea286c472892b1b8a26949b048e59dea286c4788a5110de227443487db09ba2adc0e58abd11ca58e448a8a8d0c8a49b42eb89e70bc20a9c56293270882262a77ac1cb157a294443a8811279600724f3c5470a6a150c1c4853d071a55cc4f348f183962af421c88f094a3093c55284dd156e13a40e59639157a573428b88f1925610cc48a8a8c918710e432244dd89ba5b0c4c544ddac262b141c7838d243629440e596390712083c0d19299134a53420e5c24f154a23c41bf838d071e18cc26e921b2c2629445628745118614144c5820f2202068c434929929a21fe40e5925491871374b098ac50e8a0e3c1c6921b14a20e24b59898b041e5abc94c44dd805e2a341278aa500560e241c68ab709d23bd426e8ac50e8a1b3cb1e84070bae3bdc4618871220254c44c580e912553bde3a2870089bb137477acab71dea22c41278aa509d243d277ac24f156e2b142878fcd1de93bce77b8ef29f9b2b141278aa509d20e241c680e90816175c8aa8ef98e8a3d4c8ba92d29def0e241c78fd508fa3fea77ac38f005e2a3449584351dea3fec0178a8d125610d41278aa50cee0e241c78ef71e063f5277ac02f151a10d40178a8d049e2a941c4838b071a3bd423a84731f993bd61278aa507123bae77c84711dd53bce1c5838d071e3bd477b84151de54a7e1aa8170a51b001cb32525f842a519a902c4332479459e2a991370ae2459a855c74b12a542260b5949e849f093c1c4838f2d3d252e43488fb129642243b980fd01f625ecb5e896aa11306ac1a2897292970d8c1b4801d12d522c61a88170904f154441388b091ef23dc48a894aa07f0e2c1c7868f24bd376e10c963e9b3705ac6e34aab8a8e14d42a1853d07160e3c347869112a233a44a048d78e8a22eeab190892a61093e257824e8df7164caf4424f8df6093c45d94c7003a05c427c8745041e146c43487f911ae283c19c8a4d261a0d344ef4a2987160e3c5148ce91501242e1c5838f1215235e1c4838f09fa122a45dc6cf0972030c27c8745041e146c43588a707120e349a4870089731d14993424f87120e3c12788bb1265093e1c4838f049e22ec4c5424f842a1bec3a28389071e093c3cf886d0972146a127c6fb07120e2c1c7824f19d222ec10a874507120e2c1c79191130205ac98c80770916139c28d886d115e1e4e9a286ba8cc709f42f08f6c849f08543a28389071e122c273851b10da22bc12796930a1625ba127c2150e8a0dfc1c4838f0fe2093c33188d702d21a4494493e1264a064435b822f02861544135857300ae00dc824848b0f26139c3e3813b10ee146c6ed8aab10d218549af48d787120e3c4b788bb8a16122a331c6630ce61ada127c7f110ae0854997824f032205a4902424f842a1d142348389071e00dc24584e70a3621a443a824f0282057c3c9813b11ae22ec0d5920515571a4494496770d6d235e1bf838d071e486c280897311ae25bc0d4903f2649093e42f84e7006e11a41c6838f22fa22ec90d850112e646444b7935f0d764a248769325057e15b40a1805304d6093c0af87970f9122ee2518aaa8df722ec6cd838d071e1bec0d281a31576486c52a46fb92b60854562874b1176139c28d8875102221a44ad86fb042a42ac50f9281a29a0072855c3690ee603ec08390aa8df70e2c1c7816b02d21bea93bc74b07160e3c35b8d7524bf1a4437d523381d61022902c4a3145d27c61c5838f13e233a450551db87160e3c4d78ce9133d46461c5838f0d1e1a44a104e1d8c3638728c1c6cf0dfd45561a78170a2632aac6748a32a217007449f510586ae05c2855c92f122a2a427fcc60f25e53f5e0b987729d131d443234e2b8e9e10cc307887f10e2597a6cdc50b0a12263a53ad6bd140d29c60178ac094db4e4cab14a6984ce39ca532c6cf0e8e1bfa530c0cd1ab529660fd873c8503011c2b082811c5528f62b094aa906b007450343e5a7e20e4a009c013106a0f92513c229007e028c92f49fb8452156c2dc932b04810e563a29548829305241ca8815104221243b183e107564db24f6c74529a125de00391b29293156445f48ff9b3605c2472c6110c1e2a34b5e8a1a8feb15dcac8464f8b12193a37dca3919d22ac228cc50d080d10c62eb95c483970a9c90941718a3210c453a801d13f60da41c4838d122a296408386fb0fea1c544bb820f221605c4203840b14ca142406184a911ca29840e589488e2b584c01583890a1a03a4b1e41718fea05c443487148feb10c453a802b0a322454b098a690712139c27688ff2c791c564f6894902d6146448a86fb086229d4b098a6914b20e241c6910b0a36101c38a87f493db10c453a961314d212bc2598a6114e213a446841718a32245437d801d13f62964083836902e21dcc0b589488df710c453a961314d206940d5913112ed05c642f8853086229d40128519122a584c534801d13f62964083811d06d20e2429e8187012a55742c484af0966298453886fb0e9610fc81084e9051a28f48859105069625dcaa48389071e07840b884c7082a3fe42ab89d39d1240547ea491587160e34abc48e587160e3c67484a91fad14662188a7513da4a7c53488e50186007428c8a6d13f6) (ReplayFast.packedGroup 6 0xe2c1c6838f0cf619f433a8a55207e486c55d84e92d7e21b443888570a2e0f540b78a3906ce0a0c23884c11f96107443f4283805e110c3278ef282df0e3c1c68a5524362aec1bf838b19d22ac421f8fe909263f241d4816f1bd900be221864f07120e3c0178fdb1ff611cc775402f8886193c09f81cb07160e341c7867b0cfa145c52a8a9124365af448a802f08522aec50f892f158218242748ddb1b8a0864141918c888704fc0e5824f071a0e3c2218a45154e486c3a08a9b0d9e20d430b87ad14f9185e1c6864f071221547e788550c9e072c1278aa7071e0e3409f8a4524362a6c27596bf10d21b3c3a08443106a21ec30b861311d20dfc339864f071a3fca42ac24f0396193c553838f071a04fc522921b153613acb5f874110d21b3c221883510f6185c309838b083a21547f581cb049e23a41bf86738cf219cc43b93f290ab0e241c58fca906b0d8c1b488348c9f04fc0e5824f07120e341c7885508862914553921b0e822a6c36788eb14fa23044bf850f0c9e1022475d6bd0f5a0da450348c1871e0e3490d8a9b09d60e2421a891d01d2102c2eb8ef9067a05c2458c47d1df521561c783890af11ade34895188a2f0e241c6838f1f9e11c47f844818d221ada220cfc11f6a11c47c641df87160e3c5248ce9144505e60038652827f05e409f81cb0882093c4bf867b09021d0436881df1be61bfc0eec1dd2019077e09f81cb0882093c4bf84ef003a25ac0b8827d12cd05e60bc96b30882093c0ef8a9b09d643d48aa41df839611041c4838f0cf613d47f0417989ce072c22087410da20d94127850503be05e422190f50f5a00740b88a7d140e186c43f88710a36145c10a84a9129905e6273850503be072c22086d107160e3c33d88550d1212840bc92cb1555215627386d10cf61d0437f88c1115e542a277c6d1043637ca24ac64110aa13ba0efc4410396077c3688df3043645520efc1cb08821d043688365049e110c54d8a9703561eb453e81df101e21fc30d9281140d077e438885b100a146c28b91d503be105424a47adad7a24540178a07123a2a8cae6861122c51106220813f131e5b0c2208abb027e263c45881cb207e093c55383650e9613a48108ab111d621a443a887b0f5a204494047ad8f5a287a475c8d1042a12a44ad48b1871a0e3c36586d923022aea09fc24f0882072c0d1813f154e22c40b891110622256a472c2fd02e122c60e58441027e083c3a5824f154e13dc87947ad8c3618445388a90827f07041278481041e04fc458824f14fa110c0e587410f5a281c00e8dd703961d04401c8750a351eb636881a306ca0e241c6861b118e22543d688a7039e26949a8413f91ca22c422181cb0e821b440d18365049e0dfcb5e8915005e281c48e8aa3041603ec3089045118e543c3d687e5100619e40e7911521860b1c99e80a1007a04fc1438d6526952396458844303961d0436881a306ca093c10496b111d6281c70e8a7d208a245407d891c91771b4496348b18da2072c33d92c68883584c22046d587120e3430296b88a33084c8db44dd8e9a52a2221c1cb049e0e2c1c7890a8883072c22184dd0882277c28c81cb253e1d2c491802f11762a1228cc5fd132d11063a58389071a17ec0178a850a32248c2058441080e030c4c284e7034646aa28cd53110d221d43ed88112ac60074ad98a0e89bb110c2fd81cb049e0e241c6874b09ba14644bf840b0c9f030c99345198bf60e241c6851889bb17ec1c4838d0a3213a40e590210e9600bc2fd86d90eae0d941c5838f09ba46444bd898119d225bc327801d12d6186c43d886911a2085425489328c9f1d2c7a9886d10d222bc43d93e10c12193a26ec4e9039642ac435909d0bf60e241c688f08887072c127838b071a0e3cb1c844315462acc81084e9155a137487a801d142e186cb0c8a8889bb0e2c1c79021155a33a451a86910db213a41b2838d28c621ec4c4886911a20864b0c8715124d110eb1c86ef06ca072c127837f08862a6c47684dd11622a14b5e8915141e248c3088219087257346ed964110d2501c2c5859110f61b5436b9060916323944c2911b1161239621991052b0a21d440890028c8310fca6c4443ac72093c22188e5122a1904307861114fa27fc27488eba1ea0072320d639088623940e5824f07160e3c47584330c82241c485c68f0d225aa2483c6d906ca21eca31886912fe56148824641ac72110c47288eb0866245436c836503964084274851710d221ec3488715232219042c4859323b623fe1c4838b20111906107851710d642741c4838d0c82175c478c35111fe102a475c91506ca072c1278a7d204228a434894630e2a25ea472c6d906ca072c127838b071a0e3c48e902109d2247c485869111ca21ec43496bf0866586448c48e58c1e184448c96bd120d110e0d586d906ca072c12782190872573443484430d1e36b44724443ab9a21a40e5824f07160e3c2218a9719d228b434888e590f6183c3088a7514f9110eae6886910be10e410c86ef09d2132c264844311ca23ac478869110f6183c3088a812d7a282a478d5cd10de2274434843904320dfc495887b0c8a4f6434685b90b224184b178ddb003a27c2472d5cd10ea21a410c838b071e2394495887b0d1212840b187b301f603f4478492b8c1e1844478ca292d7a27c2472d5cd10d20864348887b0c1e)) (q (ReplayFast.packedGroup 6 0x1e3c94289fd07ce48fc390872d0d6a193495383bf080d1ad632789f70e8e2414ab1880f10e2573450946b38c9e086c4fb4697943a2834341c64f027e27da33ec0c30006193c4fb85d70cfa28743a3868312d20d84106838b118a2832341c64f13ee19f450e87470a6e1514001860707fa10142eb80c301d22414ab1880b101e202442b878f114e4a144fe86230f9610a41d88a09068627cc9a884eb09ea28345019301095e05ac49e467d8cfa0d744b4467d8006193c4fb85fb14261c1c1fe85d7018600a400d81c1041a46e4079880f0f5636bc50694fb03ee001c3e5920513f9000e001835b1439000e00185ff06b225a432789f7068227cc0d184f92ade030c6e14679a13a20248a645bd873a1042144c0e72b2509362d5911280070d6c50e864f13ee0d644b4820d06ee203444e88070ff2203c3d5880b115e284c3a882a111be089c1a089f303464cf492a824d127a0c541808319133227bc50c859305ba0b7c34886b50cf619e42de80030c1a4d7a001c7b70f721e5c3e98289000602840ae81c88b7b16f42ec8642849b193c4fb820d06ee202c4578751046209344f7930906060bfc5048a190df62662126c64f13ee08341bb88070ff2495499e86d103462024453880f0f56202c3f8875111be089c16e82df02d219f40aa84f9039e1c0483b80a1272241443e886970ede093417a467d8c9e27dc10683772412202a33ac4f314c919ce061956e831b0844040818c8c9f193c1a789688c9f193c1a88a1c85e747fc179464f8626193c188893c8c9f13e4327830f1331193e32782fd13dd193e19c89f314321d04104834d138619cc0b4864f2d2519ce36881a30f361e743fc909d114e49540e782a70e01193e03b8081120a088c19c87a713e50e2e0de838a8c831d5c509864113320c5449e946b08664ad44fe46418dbe1c943aa8a190c2e589c4fe46178b2600922c7c80110e200ba2a3c56120bd150e2be827521c5009610d84330c1e009229ed5e90d0652fa29ac5272861145e2b9855504d21662286c5611cb112c645580432081120e3a3924b200511c600e86e50dd2167a221c75b2c410e362bb8e4e871708cc375833687130834105891082e313e4380402b978230fca638c5a804b1d448d0401d871605c400e821b2c5e110c0128903122a093c4eb4025871605c410d802b095a00941c5817107120e3487a84e72465110e015850d08e212c410a801d28e64534b1784331016110c83d84828a1b01dc28b44b1805612cc00e802b095a143447b843328e612c2286c01d023a08646ed8025221512c61898170804b007487a962f09ce0092241ca81122a247a00ec02b062e0072012d6ab12390076258858f09060074012847182e20e2e189802a804b110c012853d04c20e2c88c847104364534405879f0fe2143451791df128114362a385350a8614f493d89512a6e24fa1c5c02b0b560e241c584712a7d00762418a350962163c2218471155a255c34c817326321e6c3cf87ef10160bd41228a1710e60072258c02b09660094241853d04c2163c4dd899f096243ac28644b186ce00ac1c58dc92232269c4cd8107088611c44d7893702d61a642569319042a26ac3cd879f10a61dcc4368641033e532c4d984b11381163e03b802b0a2f0e241c5858e8a1b00ac1c4838b2d7626ea260c80d06e9120e181802a88ff0acc96b4471896600aa127c21b049d110e253802a883b03f421a91712a610e3e066837f84fa3aa2141c4e721e9093e21992a92979077e40891b683970d8c0d28dde827f13ac87a402f8e8a146a015c38f071a04fc90d81df005608540e5874b030e00bc127838b050625fc8c8898508862344436879f0fe222bc35d8589096a33a44b78169264a5a4c4a5826b11fe257a141c47f027f077c017813f06ba25ca0efc1cb0e9600ac09f824f050629148a0802b027e05a40b581de85070e3c1c6921b05060dfc12795a715350dfe0e5874b0056061c127838907160e3c880886d115e450489f816300ee12d425086890f250a0e017833f02e100ae0178345005600bc48a8715023a584c09f81cb049e0e241c5838f148a25cc5268945083a29043a5910109520254436886914920f4442b885f0d1e162424790f1220e0eac20a867d13a500ae0179613027e072c015854307120e2c1c6838f0506143436a847109062384526890f128a107414e874b09d208642548ff51fda3f747b988d11492170443688690d1e215c42f849303c2132436988b106fd120e141847f869600ba238c02f027e093c1a58a44850700bcb09824f0506110c54d84ed12fd110e27484f713090a0e017961303960a0c221874b11a2440410c88fa8887072c1278a9b215625fa20ec02f2c2604fc1278a45149a251421f84a914910a0e436813f05062514254841d14910dfe457885103960dfc359848308fe15c42a9804522d110760e5874b0d1e1234457824f096a1aec1c4838b0b1206741e84283868a00ba0b7c3430a1d00be0178443227205ba017c8e50396193c221816f09ea5afc43688af027e00bc1418a22805f072c327844302de13d4b5f886d115e00bc141c6912a1500be1c7838d2436072c327844302de13d4b5f886b114e00bc3a59183146505be01781cb0c9e110c1c7838d027e295490d8abb09d25afc43688af24ed00be0e5874b005e110c327813f0712) (q (ReplayFast.packedGroup 6 0x2fc2e9829a945f087c8b54a2d822e00c2515c2191be528a695a89de94470cdc10282cb2285287e21c821922e50006000800d02b928769e383ac889b051422642c98c360b2250dd34307f6486a50cc6cf09d621ec3fac869005d16762ae90868b3751dc3fa45218b3a14842cd4a178a1606cc49383e701da102200ec01d2cfd284e00e968a81b3007406c4a0f803a5a3a506c01d2585282e00e96008dcf00743734a09803a582a0ddc01d0375281e00e962c94070074adc41ad803a06b234dc01d0d3527fe00e94688b3f00742cf49fd803a52ca313c01d0c4d27de00e955493e7007483549f1803a390a4f7c01d255527b600e934093d3007486a49e7803a4c124efc01d23dd234e00e88d293b3007488449d7803a42c236dc01d0db505de00e817682eb00740ba4181803a0602018c01d0061152e00e854a85e7202c40387f10ff20bca4e9d3ad0181271e1188d77138e0f2c78849c79e421fa44ddc47d1d891fa63f489bb04623b3a3f4c2311aee000c1138233078a0f2c3f482451e023d3479f8f3d1ea23d0c7a08661070638e413f91668fd308c46bb83cb13a61fa478e8f0f1e42271c78849d384623d3479f8f511e82271ea1f8fff226d1fa64e182311aee0f2c74283c50006089c12382691efe3f147cd8f8f0cc250fc1c18e390fd209fc29649c3846208cc4e0cf6b04d23cf24ddcec504d23b924d9c34906be25c24d7c0430cc24daa4d5c1430cc248aa4d3c34d122126961a889ea933f000c1b4823106b60d641a68a3714a62634496935314e64c240d180fb06ea2abc966880e933726641ad8a3706022562126c75b049926662a485370a8a14fc4e2830113d12626001827d1442263c1a1838b067225b451889891449211642287ea932f156480a4845908a10ea4c7ca21068a28da4c5c1430cc237b246cc8d911ce2e6c4774989841a13cc5cd82a72499261612288f692ff210421d40e781ce25ce285955681cf039c4b9823112fe260698484b492ff039c4b98265069e0c8a2dec50b0b79242e485840a81cf03a41a780e692fb1384b1e40e7a75a087c0ed850b06860d740738003046208cc4be830304fa25fc1228f3c92ff28ac51b9139144925f65298a3b2272290a4bdc72d0ca925ce04a92fc92df23ec521496b83f22962497c20f125d25a610789ec850311ac14049678c223a224afc75f23d113fe36f84fe92b7086cb174957a96e247a4a8c1b5066d19be3a99584899f19bc267494d9b9a36824a5c6df29f525163af907092831d4ca25493f89fa546a23fc0b308fd24f600e82bd0006447249bc367290124ce107910e925f1d1494c492b8a9255923b5c22f0ed5249e27e90f8847300fc11c4923841246f248fc5cd20ad24761599512923309b4aed4915841242f2487d1872945242e208850507e1241e1198905aba23c5a341c23305131a0c7b240e781ce0a24481c34f139d039e1ae821f21ea139c48180e72a55240e273821f13d613aca8189dc91ff15642f248fb80062a6452e92f513b11f8608787ca8e3f08c40b4816b133a4c244d642ef8fc61f840f482ef0e3d23de8a690a3058d23c651d81a312e923b627c897491d7244421a8a5683bb1b443a3935103ba4942474c4f909d6260a472c6cb0d9e1b44aa948e18e8e558c9f288f88aeb0cb42ba832e91bf20c474748c181d203ac4b148b194a613ac52548ab841a4942451c2450b2650da3e9c971019a24322bac2870ae9190615080290466006c4e542d381e255ba001c00305a61af43e98641086a228c49242d385a6000c455823104661af49aa908111fa1824492830f0466244410d88b112023d9478b82a524c122c6488835b125a1e4c1ac88f8915751cc08e82d3000608c411990811156268c29b80290a8a08cc00d834f069a0d4407989930c0e3afa455c00328e64d54399953d11560c3c51248ab800651cc119823121020c3c535874f04620c5418b894714de4c54a3e807710da09e4457958e8c831904118823321022a1a194c32905d60bb48ac48a3846208cc84042d3800608c4119908105a5193e9a8924d0c9d21ce1ce840a90ab00a42a2840b2d361042428c68905f520d63a3956285a7000c32086bd05a61f4c3f7c925086a2a1a169c23104ca411cb1b8313000608cc11882d301ea1af43f7892514d61d4c84b80772bcd1fbe3a78231208e1624001823305a603d435e82650036425c03b913b0fde579c00186411222295c3a782190632271c53747ef8006190448b802512211f4e00186410f4f10e43d347d1887224023d6d21121161e9e21989168f2713e48454715ab3e228c9e546fb846606c236ac6d5130613a44be46d589da13dc54c46b5819a2e6a359ce991c96392234bc2171ff1193e490838b1219190608c862f2b59125634c849480071a5c4b480030c821acc32789f7223643d49318a0309ce13b41ce8a0d081210441f385fb13fa10cc509469786ba000a341ceb705463c5a001ca1d0c9e27dc00191391405000e50e8683141a193c0018505036627dc3a386b306f2202c42b8641239a24f41ce848b094612b421e8a09265e2862341c6831439000e001864f0d2d1906001864f0d6a190434bc6970cfb0e2c1b046418c9e27dc33c86b512d219f4061864f13ee36bc50686df0a06190438846b586ba193c4fb80e9120a076433e80c3143a1a5c3a39563101e) (ReplayFast.packedGroup 6 0x24341c586fb12421c8439684eb12221d1c1bc8809114e4d3432742f192220cec4968917000623e41c482f112020d841c588e11242201c2798b9b14aa4932178c33b122e0d0447c892d12221d1c001861b05e2243219dc2ef124a00a42a287570676246c2fd8509073a101c27f83f086770d440b0891705de24942fd88eb06920cec486434984361d4c2fd834712020d7c47c84f7034619cc6ad4347800609f49758378867700a4119801b06960d244e5890085df1e9c0b0c00306d20584308874f068e0bbc07d821907ae0cecac3935b229a23dc4078807101a1e3c3ed889d1026430c4b3803500ae16ec153854f0ae609ac2f5888b112222343e787c70ef61e1c3b38e0f1afe021c9bf859903460ca49e143d7843203ec3a78611107a20dc93587e50f22226486182c7025604a49b0864700ae00d42dd854f04d617ac44588910f9e1f1c3bd87871c1e35fc043937f034643b219dc161068e0bbc19d8219000618448d18dc107c6141ca0380030b360f541eb838501f6089c20e90bb143e37146da8869006a01642a7857110be17ac830888b0da60a2cb2a84c8883b000c2cd821909da12f425f841d250a1e3443794bc883b0e1410c800301f61d3c30883692c8252f420e854f10d2495c01a80590fb61fe443d93d30aea0b1a2cdc3d7043203ec3a78611218648843f187db10e21e3c44c965f02564d8432380350a9e49d2283c2ef02c2376c00143e385de05841a3833b2346000c3a786110a0e1f8c45090c326c2191c2a78ddb1c2a20cc9c7433b80062a3c52b835506ae0cfc4ea8979244628fa177c347125a0bbc1a8891085df0d1c49689170006058430887ad229a086c930880f100e203441d87db113a49bc936896707a6153c17788f9067613b4486938f04fa208480e434782c20f8ca39800312220d1c47c925910de227446789a712010f8e0b080030c220864a39940707c617842eb800309f2371406180fb143e01dc30893d90b1208643a7925924ae08c4ab78a5887c71784001861101f61d3c2fe83e3238a000c07d861104320f8c3f182c7218617642ee85e10e9e08c42c4859b107a1e44095812900ee09ac02b868904f2236a2cdc00301f618441f187e3058e430c2ec85dd0bc21d3c1b48227234637041c280ad00c21f741358689250a37143c584eb0de621ec3b886950d26166a3eec0030fc6430c8d180ad070a03ec30882c70ae616242ec85dd0e9e0da41138a1f09ea13ac37987e9271e1dc443f882f0d16220a344c80100060da4113803504d64f4c9bf86d10efe21fc145857487c717642f0821910e21e3c41d9339025604a401a91a301460f8a2fec97914ae0d4c4ea450790e257321a3c00306a60cf4528890085e3068c001810704620e244888379101e201c9cf87db26be058c163868905e20bec484433b8382000c0148233003624b41a4833f01e6240448884312415058652e8161068e141c19d85fd069a0d0451d45fda11613e427684f70fba294c5258a430eae17f427f47dd87160d2455c433b92e226cc1c5833b131a25d4474908a8a0f141c1a3816114721f744ba897121160e2c474834513191f7610c80030fba298c066925b0f1a21bc4069259229a29cc51d86e12aa51f7627687dd2116273a532d09d2bdd28e60148161003603cc28383470466086451c896312e20e2c19f8983131a10c498d4a398432000c51c8a63019a496c3c6886f24b229941a88a5294cb0e2c19f8ab894c727241c589dc94731f7419c89c88fbb086400180cd214e496a283c34702c223e4486838b124213b419c908b12210d1e2838a390fba0d1a51cc507069a141c150816114ba298c53285ff14712996113897511ce49745394a6386b6141a51cc0030ea619cc90747dd86e6269a283c02902c2006c07987dd1472141c42547ff84fa1ffc98645078006089c283827d12c6237492e4507800649b428387e28fbb058400188f9122e240410781a304fa49b43f187dd10e21fec92287130a3d28e600180fb0052058400d80f314c629944bc8a5713aa1d4c51c4a6594ca51cc4e74a65800609f4910926d019a1f6c695897494c7000c1a8884b131a29944f5484b800608cc4bc838f13a905861a781608a0f1d14438953082c329740b08347a8e62442177c00306960d7c283890d12024bd4490416185de51cc0018a5714e60d2c1af8a3b139e09f40b0926d07a61f7428387fb23ee299a177c00301f608c417782190e8a51cc52b88e5144a186c53893091346298c28f841d10d24434118916f04d616aca2d8a6e85df51cc10c800314ae0bbc51d83470716273c5339339263621a443787db0f1a49b4153928485df000c30d88e50e8a086407d8369046208cc53e8a6f062e268c122884b1e7a3cfc19382ee94fb000c30d88e50e8a0da434888c706b21f94ad989ce85a717fc1694a7180060da411893090616298c537868f22c6537a52eca5d130e51cc1a78a6a94bb000c49280fb150e297455f8a7114d61d4c8a6908b1472483c40784e709ee278c061883b0c0a2a7c93783d314eb0e742074a7180060d5419f89e3149e299606696b694bb4b9427c80cd2116278c1a68a6a94b309e44c94a558fb60a9c9364a51a32624320fcc1f903e25722517c505036628ba526c5630c0d29260388e34948b13cca5d4a418e9e46ea51cc0cd236928d60d681da9467)))) (q (q (ReplayFast.packedGroup 6 0x69c1a8834506ba00a400d80f3035606a41bf83e3101e0dd21f1c35106ba06a40b0878f07c6278c3a891b9101a22743e880030c2203ec11886472aa204aa1f1c62324390dfe1a580cb0a0e069c1a8834506ba00a400d80f3035606a40b0837f229a203c1f1819f034a474c52543e3819a000c07d83690f561e3c0e488cb03d2062418a894286ff033428381a706ba00a400d80f3000608cc1bf41ab8352000c07d8369046208cc1af88f112ea28ec066827d0aea3aac75181e905d60bfc51241a9842e082c4ba41a78196069c10b820b14e60d3c4c641a78a0e032c0d38a5307160d0c19c8ab9131a27ac0668a7306ea203c3d58dae834f141c06589eb000603ec1a5816104fa13fc0cf81a3035206ac0d3898d15720d3c53983e30f161e343ed880d09bf0b1438b956287c70d3c539800304fa23cc07d8227229a201c40487db0fae0b0426f87d9024e0aac01c805707c5137e2a4802d01860f9c91f850509be10241ce90c508c513fe00180fb0aea000c1b481e909fe0bfc51b4575800609f43f18801058a1c6c92245078196000c07d834b02c20da41ac834106b61074529898d042e068c1948abf0c46056c561874d2ac6203c0f484bf09ff05a418a8958897f0d04150899f13350ca60d18217000603ec1b482310c221d448dc880f100e1f6c3fc8775218612fc55c90850db207a4194887b02c6214451b44bf8ea2000c30883e708724844907958709ce592a20ec34d06b629ca1afc9a5139d0d1e1ac890281970d2c00180cb11aa0d1c492874306be0a844d38359068223e4470890d041a202c407880710121b440d187f10f561fe44538acf065a0a1414381710bba13e486795bb039a00f49d98317062a0bfc3bf892911ea24246b2932482e31b440b8435f868e249437780030a6e151411989010c0e17843208f6d068609f44864347868e24440b086ef06be1074061813f12420e2c8a5836103ee07bc28281da883b0d7c4808003068e244485f88090fae203c438821b02c2107449494cb123612bc1ce88f5122a23e487a83430a1613ac486892104fa0f9cb5782ae883b12b489c891a86bf269c1ac83410bfe238447c890d2ade203c0d180c30f564cc2065c34b0196480c20e80cb06b20d7c5358987042e12f63a38379101e21c427c8f5286bf032c1a5841d0e86000c3088219097a1f8c400880f21861dd48db843906bd12f61ac887112b623b485d441d869a032e1a5830f0195079e30885e103cd032e1a586ef02c2107425e80cb06c20e2c47440cb86861bbc3a2821909d613d425f8a6713ba22c447788fb06f2032c257875b12aa2ad434e84a3155112fe27392b523f512f61a5841d02c212f425f838b0a0a0f9c95a81b3247e137c365850709fe273a283c161042e49442eb903689ff000c2a4802d046628ec13e90c51e1a118c6c1839d1ee112fe00190f5139e08644728a67068628ec0d5858f248912f60b084bd21ea25d225ec6ef06c20e2c11984bd0e261b2c47286cf066e27740cf8a60897b1bbc1b0838b097a033425f84b914cd12fe10c82330e8e494453085d7033e0cdc3909234897b43d44e7441d8dde14dc2a282330c0e107475f8641120e030c0ec81c1000603ec119843914d60d0c10b8a4f04fa1f6476b8f091eba3da42f1814309ea21e220ec9e312b6273a1ebc0cd25c50d7e00180fb06d20d641a6834112ea239451d88f114e24cf41948a2486970d2c20e83d7137d0d2e1a58993000608cc0c3835f12ba0d0c4d0827d1dae3c247ae81432a72157c7b7435f883a26fc1a5899311fa0334188835e883b0d2c4c988fd000600a4119801b068a0d744d080f3071e25721ebc8fd126a084438f80230036026c1a58993000603ec46d8369044e08cc1eb895d069e0d0c4d189a1106a09f440788091cde3d9478481e90fae048c03c807d0352069c15783e38ede1f0cae543d791fa084438f834b1326000c07d8369019a0d7c19c94ed13410d7e0e086ef13460d845cd838b13610d2e00188fd01f60da41ac835b069a0d044ae89bf134626841c493e50346201c1a589350e3e1dca1a5c00306d20c04254899d1fae26b21a4c00311fa09144844347a4fe058219dc6df291d0cae3bf937e85e324e4040899285df0f9c20642d3843204a2156c74f0c8d058615682ef0fde0582156c2f100060b4c07d802900360ab41a2835b06ba03cc19d897914ae28fc4ea820b034603343ec85d710aa370c27b839d14f10ab617882d302c20d1c1a183590692000c16980fb0676295c51f89d50da220d413e880b100e215c3ed87f9058a49148fb871d03c22a0c28282ad0e421d6c85a8a8b087a13bc53c844f092629fa156c2d30006275413e8a5701f620d440387db058a182438e82170caa16242d594891515032e001827d01f620d440387db058a185430c86090ff20cac40488a70fae1b443a38217044e09942d7864d0bae1f6415686fd0196157c93293a0869310d4547434785e20b4c1a38341067625e451f8a8f14ae20d40d1880f0f5617fca6d956e868f0b4c0b0843506c20e2c4ea8979151e295c35a8a8285e30b4c014801b069e0d3419c80f305e20cee169843502c10bc64258a3e85a7000c48b833b125a0b4c1b982f111f2269c19c89010ffe2432178c34f05a70bbc49282f105a60bc4488833b125a245c1778925043624044888747068e) (ReplayFast.packedGroup 6 0x4fbc69041cb82d6497a0d5c21b24c106a62a885551b65069e269969682e3084c9ae958102d2090c2c494d50f41058634c94d8820706cc49383a5142d03fe2f885f90a95033e28880070eaa1b7c388873d0be6180434d40cb80924a6a03fc36b0ebe57da02ac2b303aa195a00dc14508e6112a009c55d08ee1be49f8839a800b004c0018103019608c402a8005069a0d041ac8a5311c628ec4b8874727ca201c3ed801b1442091479f8f010eea3d44767855f0c3218544c5401b84624c241808a47128605ac0409492800b0154067801b000a0ce418889428037033c03f8013046208cc79e8f091eba099c4e182371cde0f347af8f6f27763b5a002c07f0026000c0818265004608c400d800501860a8c780824513121a0c1808123039d001603f80ff000609fc0678055019605840b88005034d03fe009800304ca008c118801b1e7e3c3c1228a6901fe26220d3c0cf00fe01540098003005208c400d8e9501e60d0c7678943048a0c044c44171819e01540098029003605c41a180f31d8105c6001823112860c0451082451ea100160a18013000600a411382310036198417387eb0fda1e5c0b880f303b207040ac8005046a11ec78d41719d3a3a9411b82470f71058647188f307160d0c46c40cf80fe015400980030206099401182310466006c0c38081013639bc7398e5b1cc609fc11b82a50546091c7408e4d1d06394c1fe898b070a39e203fc0550006040c07d80cb02c2104c11988dd13d6272453183430672258c0d489cf173613cc0d2874711c2072c06280c914da203c4048805114e475c8be8675119211d432f8f5d0ed642ca02ac0130006040c0658265005208cc00d832500aa01fc0e0836101e60e3c067831105e1033e001801300fe015400d81c101960c941b08265004608c406782451cc60c4404d40cf8466000c081807f0052015400d81c101e60e3c065832506c20bf44e2407f80aa004c001810304ca008c1188233003601fc067814704fa3cf4737824501360c041888a24828f0d1c4b140cf8026040c02a807f000603ec10b81470186049c3c6878f101a0f8c41a80ce80ff000c119808100fe0914133913d133101fe001823104663cf479f8f0104fa01fa0a3c0550026000c1328023046208cc00d81471e7a3cfc7808e6304fa026c0c3807f80fe26620a3c01300060914081821700aa032c13280230466006c1ba880f100e1fe40a3809b1cde39cc13e8327034d051e192837306c2000c11981870602266451b827d086247dc0ee8a3109ce540202ac0130006040c07d80cb05420d341ac81a900aa26344ba88e11016203c40387cd0f1e1f6c0a38127018655bc2eb85ff130e1844acd82c70b1209a44e34147800608c48b780810b1224c4180896d048a09bc79f807f9ea23b3c16e84b080ab040c1a683590352004c00180fb02c2104c1b482270462068c0b8841d11ce06ac06188ed233e1e943d4909d0ff2217c3c687b124aa4cf40938147050a0154040807f0ed2251c41883011d1e28948eb824514ce0f9c7a241ab82e255bc2eb834d083a239408185ff22ee29aa0b8c103069a0d640d481712ade175c0d586d109f249420d5c1712ade040c0658161065217fc55f417182060d341ac81a90196058415c817106522afc32890370b121d6c5619581097d05c606181a30e8e13e46ad4103819624b408189a706820d643a388e1121a23e44078809041a1eac45381710bae55bc06184f9233d040e08180cb125a000c01482330036240413e890d07160d0c19c892111f203cc48886cf09e610c445541038026099401182310466006c0d540cb86b6032c00982650006008c118823300360d141ae896312e209f479e8f09048a099c081896c81ff0c0404d40cb83820d6c1a883450712032c0d188f1121a03fc3c684c08197004c1328003004608c4119801b06b60d140658901121a09f40d5cf3d1e120d2413381038602026c73740cb8dde0d6c1a8834501961e3c01481c1003603cc00982650006008c118823301f603fc1c7810303563c041228999030e02040e7c09b1cb506ae1ad86ef019e201c3ed800301f608c40d382c10eea0a1c30891d113c617ec7a741a7800603ec1b48231048a26644e29309259a276a081ce9d23ea3a9207fc00301f600a40e0801b01e6004c11889c90fa64b9c46582671d49032e001880f019603ec067857506ea28ea067c37506bd032e40788010006240448880cf1219004e00180cb034e24b41a8834506ba0d6c488890d11f2240410681a30026200440780cfa3324912009c7ab000606ac07f810303ca069c065892d06a20d6c480835d11f20d1448681a304fa24441068029003603cc46a834b044e08cc17f83751212202417987d705ba0b7c0098e9b039e072475682af008645fc4664013834e032c4968345121a0d6c480835d11f2068c0018351122208341ba88070ff2491436b91f712420d2c17f89090356079417982dd01fe040c13e88d502c2104c1138233019e004c1f38f628357069c065892d06a20d6c480835d11f20d1448681a300062444106834b06d215d418a82ff11ea24240b481e8834f141c065800301f60d2c0b080290036069c1a8834506ba03cc0d5837f12c625c413e87532ac6201c3ed87f9058a47dc38d8983248a067c8e943e384fa03ec3f1880f09bd0dfe1a580cb0a0e)) (q (ReplayFast.packedGroup 6 0xa140ce805e850b003c6fd800107f237d40ac80451c024ab440b87670aa6385c2ca859d0c761984708405f82b2154c0078dfb0d5a164c87284851b1a376482c8e3e803700041e98159008a3804956881b112e207c3cc88151092154c0088077028a197c82496312baa43fc00d820923ae05ac3d140019bde0004700838b050a35146fa8159008a3804956881b112e205441087650aa6385ca1a83d9082a36cc1d683270016003402f805d0d0a0f7c1ca82f2800337d40ac80451c024ab440f8799102a20843b28e17071609a4a1a83d9082a0eb4005800d00be017400083df05e608240d2801100ee351c957438b8716368a222d2a520990e2e6c1815887131114349849284eb019c13a91e282b3379c1e5801081a74e14a0240d182d648e446840c7a04e506a03dd41b082a4ff441240119b463564008807b098203442b08381007208a40078dfb078637ac02c80d308d2121490c8e39102a207c15487991b2a056427f8e3f018e51620acc00f1bf612141fc8def1bee028ca2c40d3a1ca061c06984df1b31034e091901480f701ec6be40d180721ab4364838a802336546ac807b00220e246f34011802236046c783c9077a38046c28d8b04da50ac9338d6c8023004471183c9077a380471383e31c6d004601c800f1bf6144c82782a90f861e5c3c380d10382142c06980d5002205640c38081096a1ab43648e011c2e49a2068d04f0f7a1d9c0078dfb0a2203441e4848907e638042878e1704da1bbc6b191d10b7238b2068d04f0f861e1c3cb855b055200e40078dfb0a22141c377850f08d212147108387028a145470d8a2701a201e40ae4515a7d6374c45c8e1e8a0f413c3df888f0ab607cc8e88dd30b724fac70d44ff9c7e4124722407b80f637d226fce3b2cf6382a260cd491c0101ee03d8def097f003c1fd8dfa80f7003c6fd84010a26145403d8e0107a2447c6bb8da31b06385c0078dfb1abe09b4a1587bd0ece358c2028e2280f7003c6fd84011bce35641e18deb284e12fc6d18e19103e1e6440a87651b0601ec040803b082a0eb4293882d002236540ae847d1c1112fe36483c30b12003c6fd85130a2a12fc6d48059082a2d245a684050d1e1d2c35d8db11166265c43882150a3512fe36480c3001e37ec28984c109be016425f89970a164c7a26fc3c31bd513060078dfb080a381225fc949103e1f148188817108216e40078dfb0a2a016420a8997105a10ec0c380ab0c7a178487291ab0a122ffa225c2150d1e4fe2218c5330b65107601c926887c7048c48c438f8072361a1c5ce011c2e09b49344389801e0ffc6fd437f8be2194a1afc50b09690d2e15493c883e70a9470a41cf8cb2004a0d4c26d268d003e0e781a9073a144c28a800f223e07cc1e84203a7da0fc20f9c1cf09ce12b41ce800f0e72080c288851504e615f40f984092c7a4fac00f8b4a83e715f42c4823109ce07cc203915b01fe19646d18e091b2a090c6f3855f039e11a48268f03102a206c09d88971bc250fc34293bb0dee40ca0f9c7390e4e144428a80b507e20ff4329963a8353003c12183cf1c0250d40338271039e12bc1ce823109ce1ce410185110a2a36540f98049013603740758031027a06a420393eb07e240b429c91ec83530e0c70b81cf073a11a41fe81a91b4608a47048de71bc237bc8268661102a459c9d385c11ba107ce273820303e6144428a963d002e04dc04d434989d62f0a1a3c04522650bce02293b6801f0bcc00783cf1b76368c6ac8267039e11a47428da3245a379a194c55f27e90c9e3308da4801f003c1798e010352073c2348da31bce09a491642f3873a073a178caeb09d62b92143c4ad095e0c8a142c2691b45091e2d1854a83f710cc5fc41cf850e139c39787270a26144428a8711039e56fc1fa802708c207ec1238e4108d63892123c46d048d07ee393872f09ce0a1c38881cf0a2a0ff41e985d70bf6080c0f9851103f634846998285026e2d420fdc1fb0e4e1cbc27382870e2217ec0e783d307fa13b42eb820303e614545fc8c03050a04dc570428783f60bc41438c0685e313a428882df89ee13d460641cf83f6073c17882df064e0bcc278832885bf0b7c71843298a22145427b8bfa864f1054193846d08d638a41de8e24864f0b7c72090af1c510bce288851509d22fea178ce3b05bf11ec6ca41cf8bae07ec2888515050e301c2fd81cf17f2300c219860f03560d4479941cf83f60a1c60385fb0bae1444276820f039e34cc3a791950a221454690860f0e9e1912143c1fb0a2213e445242858c1e10cc3a791a32052230a13fcb3b086a340213ec0431d19089e2ae942c83f736540fd8045006e010c11383cb1a9d07ee143828509ce07ec0f981db03820b7c6f3840307960f24700827f0f2a1e5c3e088a904fa23346d8942b1add0b7e826881f0f3209fe13f815e844f0d7427381fb03e6076c07482271c3d0a1e1ae84e703f607cc0ed80e9044e38ea142c4e703f607cc0ed85130a22365423d846f08f23904712845f215e0fdc20183cb1c26196471483c91c6238ec7228d71045e0e0c02c8e010b7210542a78e17143909fe2898511027a1184677427d8cb2197c33090e11c19091e23b8e20846f32ac2758ca4846b13d42748cb0844f145411384e909d6349c21a8b56844f144428a81dd086a34a20eecb5109ea2d7a0e7c5110a2a) (q (ReplayFast.packedGroup 6 0x3cea374c3370dca1ba24cdd41f09f213ac60549998492144a479c36d07160f6447949978baa28222a2c0e50b8a15124c6d02f1199214642885fc93174bb442a93810212081226ac33509aa5a824c3c4f917e5260e320860692ff2da40ca879f10da43345fa497b8dd652324bcc40b08220fb428743298a8214e41e5832881970124a3c80ca92eb18042f9889092a34bc42a2c0dd01d200c44a883608a6f151429b860692e30dbc0fa81fd2a520364494d2f112cd0b262eb897306c224a49d69529066e0bec13d8a330486102427384fd005e43d4434886b0fb6229c16492d3198d24a697880dd1251220e00f888292db17642314967866e0d824acc3eb0f952436201890c92ab194409a929725e217ec4a4833727b52526390897a928f28bc3764943a23e24ee1e8839d096924e6037825a8c9f0dac1be838b0672193a492c92504f124c610f81da925b1cac17d459d89be1672494c9510061249e94b8336924b4e6c1e848b98e1222e2490d39903de53d429c859c92371414863491791220e2a488c259057a000c1b88291066205dc00047ed803e1fb2071c0e30fdd24361e884a72af5045603381148b1f1d542c74909857a000c1b8838b05b222442c18260920f189415e800306e21d6c34d838a9207137c13048f98eb6019c15e8003012200c415e80030646053c12c88f892030be41c548fd844a0c8c17b820491f711e423548f991ce03fa47ac14f006117162e288f38dca152a3f6c0150fd91a9693886a50a9523c63a08a4491df2b8459d94c716ad23b610c8a2b0e324c72475d67d2cb9239e22a845b09692396076804e91c7126c10248e1a576447a0eec1dd09d213ac5ab48dd842a2b2a46dc5d90915236660294c71a791ba6374854a91ab10cc5a348cf8dce54ca465c4cd27d1230e289846291731c341c548b1aafa12d2455c1d70449195e0ec8656914b5a1420548a1a1b2103244ccd3d09f23012448c6a70d46152a446c6e70376138a24ec49d223d0b56b3782d49107009c0c2486386660e2a42ac3310176505a428c3310409213e0fb81fd127a5214852484b8e0e1c2c1c542018d861b1c1c541f183e2080409c40b7816e046a41eca33081520ce5d9815e905f50bc442449f893e0f42416c1a312d1204e23e866122cd1ffe2c1893a8fdf09840d6817704091fb60108a028fd7156442188be8fc7128c96247dd87fa10b494b952101ba03941e88073223e521401845d38166174c86c8a1b07e11f660c282048fa7205c20a897e8fa34f5cb0388888f9f2dac19147b984e247b23d8d1290b3e0f423d6c55327611cc611181368b3f0bfc9cd44c980ae15cc39844918bf217c42cf801c891f21b4434885710be123c248871903c21322146c8d11d160a323d5c06329991ea637386fc8f4f571c7d847698ed21f0a3d2c18109411e8e0dd84e08f231c1c2ba478b8042119a3c2c1f1040204da3b8c7230e66194a3b4c03d0f2e1e1ca2046fb9f5a3e8437d8eb68e7b522c7ce47399e363da41528fbe8e5f157ca1c4727911e209238fc0dd00610e1e1c183871f2d0f7e34883de86ff187c1bf4717a11e0fc2389c9f30ca51c0609d941c89b7136c37ec5cf07e11bee05181c7007a1e1237bc6e709c511c61b6847107151b7609b93ad029e27b236cc1b9036a00c2369c17b029d1b161fe966287bf0914362432d84420434102405b8db2083c468886910be424c1c281a5099221ac84e87f910da1fc41b2874b1b5e36ac197832d2716028c0aa81510ed64db4822884f00b61fb499295fc865343bc2e4840a80df01bc035820485cb11f402193771036225c40a813b028619843698329270e0b92173c26d245d029e0a186610aba41349ef8815103e206c09d88210f32225ca1f82e71d1e218c9b3868502d2068c92a82090e82200446281e9014e0f7a02ec55d008219841c1814308fa4134b3d869f102a206c104914f038604ec44b943f05ce1a140b486d10e821c04aa588a72c6601743d846d7a67605ec23346d38ac23b5235ac47d245d1a7e23e886321964dda235c69f08d63bf423b8eec88d711ac2368ef08d3f3bbc77f46958c461f2c21694f48d1304648a946838e964f8481c96928ceb0dac17c82f70c3202ec10246739e423f141368e828c9f431ca4c40018002288a03fc00100fd19360008a48819700040654645800253fa320c0012d29135e00084d68c5b0004b4e462980025a8a30cc0010c51036600080d88c2b000494145fd8002556a2f6c0010c5917ae00095b48bc70004afa40b1800202c22ecc0012bed16760008e928b370004a2a458f80021a7a2bac001256d149e000901e8a2b0004985451380024c4a288c00122bd141e000905489ff000436e44df8002437a260c001203512fe00085ec891300044eb43e18002412a1ecc00121050e2e000873c840b00041024327800257dca2e4285885a4a4a0acc41500b257fc21d405f8282070c0af401b94664702008c52707c100060008d94801f418ca0d400180220f3c1c58159008a003c6fd8e01255a2064447800107a60fe425f805f04d20a1423e801a850b05642a98df51ad235cc1428e4480bf000425f800f1bf60fe41e98df502b2011470092ad1032223c2a9805f1c8a36446b482858c76416202fce0107b2006e00084bf001e37ec1fc93eb02b2011470092ad1032223c1c580110036) (ReplayFast.packedGroup 6 0x90c11893ad065a252400785f10bf625541508633023a42a410394f513da0a243f68967027a070449883f90fd60bcc23e8ec11e420a8c7b742079d0a0ba49d6832d2ce2252400785fb0bae0a84319811d026e471c103836112ce0c94519840909ce1cc40538f851f263e1c7ba82e3082a2112053c5d70812139c39882c91af23acc74a8eaf1d823ad423e8415014d0b2608e943d21ea146c40b886910821f6c21d91851fa6333416494f08e633adc7c48df11f663e5476f805d1ef51b76048832d001e17eca6e8955107e189479283230e62088c19c834f001e175c4aa86dd12ba271c9da82a313851b76a9489d913da239c36e483f92aa0cb43e9d24f06451b560bb927d12e11a6e75b8f891f663b7c7bd88bd1f590cb62d5832c88e31a6c23843c7830e12bc36a8f8d1efa3b8cb3d8fc0865b28e4074800f065a088c51c87d3079e04e408589552136478c9789521252e0ff432485630bae18cc08e840301ca17c419c82fd0b4226941e1800312ba425c1e38ffd0c36151c12289891e11186e7a28f4301c63cf21e3c3c71cb50cb651c80e9001e0a844aa8a390fa620fc04a929703e25484196912b0216478c978822123f20ff407a8563023a0d841928403080a47042d0854500060c0447b88e9151e26fc4c78a730c36261247bcf8d1cfa3c6c2a38f4a913341cc788483f947203a441f48439ffa39d241fc7d31472003c1508361079e4a5ca90883f1086249c19b82311259210e4aa8322907f003c51c864b0be219242b1895525e211fc08691191212095c191481385f60c8a3f6ceb11e220a8c7af47eb9dba3b6c0718ed68fa717ec007c00f0ca11c062aa905e8db3479c78046cd808e15cc13487ac8d27041c47b42758aaa00e413a466b82ee05d419144c984d613222e9c6d906c110662dd881284eb09b486e400f8b56003a0acc8432171003e1e1800e81c7105421d96031d1d003e0078f9d1b920f2400782a114723c7c7d885a70b421624319811d1f22386440b8841087610547d380e3048605648d2907121de174c9f4875707f603a42288fbf1f023f1ca8f889905ca3b9a0acc2a112aa28e4a3285a104ea295c519866a81c7003c7d8811d0c660a8478f8e19102e210421d84151f4e207c3be804722323d3c51980611cda1f4a007c3c30792003c20c80e3234a09d451c8633023a3c2478b95d31e2216ec0ac83fb0e7211dc790441987920a8451c8dc90b4e168420c80e31e2e18cc08e8159079e396a071c0e3001e25548d285a114ae09d41508a3928ca19ae94b80e902f2259a071c3c901c51126196914481c70a8451c8dc90b4e168407184199466174c9f490d921de0434aa1845723e212d2071c11d0c66038c00783cf078e0a8451c80e9016656943298757116e090c2c484191ef23e1c7d4866b1db910662dc8361080e0c9420c850f096e112420a8fd31eee3b6c7c2866b85ca11f474344498876580c1ee441988d2121420c84151fa63ddc76d8f8505ca3a1a20cc7eb08763e2c7ba8f930e0220fa1e3ce791cee294473a40e38542003c51c80b32b4a22dc2ad85a112aa04740718f891cf63e5470c8059102a405409d818706460ba47d98f7b287e3b7a071c2a1147202ccad288b7048600241188955009204bc09682750a861fb4a3286531222038c3ab8360801f0f24522866b001e0f1c319811d1e1228947808d9f0b76156401d87eb117e015c40a8819202a223c2f28745042a0f0c3b28a25070208b439e85770836106483c887702d61a4c366915910fa02a442b87630892124a522c00f0fa70f3cae9466b801e0474525800f054a0f3c737400f801e0f1c1e78e5b07860a8488c8a330c6604740accf111e26291478a400f878e003c1e19119054228cc319811d007219ac52482671f0a05647c3466b9e823d0c5228f44801f0f1c1e783c322320a845198633023a19ac73a8e791cee011c00790b88cd739947338e69008e1f4c85c43c7920a3c5c51c82a1223250a42da83c7023a39ec7a3826700ae559c7c443c7816608cc0618049025e04b41e3808d1e2e3e247a38f95006208a470c855b070215dc4cc881510ee3dec3358faa94b303740ba89fd0645295e111914494a717045294a5592f60d8223bc55908ee1be48034a53815a10549ea941a94a310544218e18949f05dc17d4a4b854a3cf45128a4980ae099cab345cf8b9e1bb2523c8bd00b90e361c1838c948b10543f54a438ba20e2a51fc4152032580c21d4a3b96f62ddc88d8b6494730f3c09a4a379af6380c1548da0944b57047c84a239e3e3d3c82f8e808af715ec35540bb81760a7414d81b50c4a280a362c6c5240109f62b9827c8bef0a849c08a248bdf17bc2fb86db122d255604b91fd1446469415085af01d225520bcc75702f128c63ab80070ca928966e792f91af5288e119920123fa4bc488c809704e64464510c4030fb9286e0228ec4942f050c53b4a0d8ab636224eecf17245a3e224edc3c90811275e19c94169397236c25a40cb80924544065461986e2186400b801f004e57c45064111853a57cc2be8110938b070407682f3027a234a065c867019526ce44882fa936311f49ef4791ac8e1e448ad49a7811a48324d2c54b13da01fc0a7495d934226fc497895c924f03a42fd83610ac616842a285c5011a249a4cfc7490d752676a60874b176915862ae8561244e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1894a89872d12cd051e2d3854a8177041c17e8107001e02eca9482c713f902ee053862504ca3c9439982fb020d029e08382fd014e0f240838147014e02ec09a80dd01ca003c163837f0b42169c074844b04ae1a0c01846d5890a1b4a341d1a52a424a5c00783610526053c36a854a88971a0c0a380a7017604d400780e9252e1624a32844a8e2f1c5c2a5444b86c20cdc519840709ce173c25190f508951a0e08380a7017604d400782c70b42169c074864b01fe1a8c479836086ff1684a908b6b01fe1dc417d42c7939e27aca6388c081770f3c053c0a701760a4689483d0817709940538651026a35dc927800f0d0642a41de87dc814f024404686510176003c92786830caa1cfcb388949020e0b1c12182590b0a2544048808d001e1a0c2e98291079619441b0800f0d06174c4a4833725da02745198b69028e041cb3889490ca2003c319811d1d0a029c7588f1113123e3a148c00f028e25cc48f8283126102ee007924f0d06051c083826506fe0244046836f23da043406c86512d06469405d924f001e0d84148803102ee053ca6e8a130dab117422a8491923e124487a4683939e27ac89c87e886ff0244b38810706fe0374527437faa520bea163c2fb0daa54a20a3c303020f25742d085a704ca0b1c083875f2182436c1a7833904460d442c4898b001e04741e783c9026a4a5ca9081391d0a030c1bf80e5135227240a3864914461a0c5e68c83105a31da341d4370d221a0c12293fb1e421be463a4147801e22dc4d285d7028d27265c78b85105a2d9a4d4c00f171a2f746408cb726663222341c68304ce50da4aec2650ca2175c163875f249e45249968d770122041c19c8223134e0d444c5800f29ce051c4ec89f311ce00c44f69534828f27ac0a3892f13910b1e4ae81078b561d6c32a8265022244641898623001e18244c58b8718de31e464584ad042a09140838007191a0b1c64b91a72995263e2fd817893170dcc4c7895d84ca0c8a238d0f512ba262c27c8cb682231d6c118932d234a1894af596832292404c2388110931f27ec00785ab2cb612b4253826506e61d6c32a8623265a2da41ba880b100e1fc43ed916f0ea643d44d4898f227e4c424fdd0f509ce555a4d5d0a907a106565c38c8f02d6085464a88d1089621b4434879f0fb60654135918493532f5c5e595371799265e0b5921e931f31c464c8d4b2309262e10694892b0231f22f3c74d20051566395899683d715640f585e6931300fc069498598321e845b94971a1ea32524b5cc19184a2dcc60f95e31839174e0d685d292bb2f74ac08bcc92ab002426f43d98a72150435583d8928f26ac120492992ae295219ac33512d5249e1c289fa8b9f43d448f44d78716135c2ec81a70b9d247e64a8b87192e538c646490985f61cac4b3444b991e32542258b8691b31544264449185be3ccc2488c0085bf13a416f461ba6522f02196c1f5018205da103c97b0a1d003e1038313001d039e3f489a8801f003c18c8206801f039c19682070eb6452400745458e8a45e2248c4ed298e34da007c00f0bf60a844a48908858703a48ec893081cf0cb4103800f01ce100c202951f0eb6003c2fd82a101d21954310836122924bc42fc8955011a12b42a287e90055039e1e5832d040e1d6c8a489550caa3c9430493ad1292003c2fd86ad0542023404883c5095a129c073821f12ce0c0c119827b253a1244204865909ce0b0c87a861b0fd623641228a3b188e553c5de48d9972e33b4aa78bea8fd73b3c7a08f031ea1186e6668be32a9e2e42161c02b21ea33ac6858cc502e61a6416140e7aa524eb4103875b065a19544a49149001e17ec4aa82a1123e1fb44b3861b005a152407389a908c615e230dc2a1065a25249d6800f0bf6081c3ad8655229254a448f896705121ab4319811d0922196451a83f90fd6186c7818fc50d9a3c823eccba909d62eba372c1690f410cd619a83610366431a29fc5110fb1081e29f83110a7e0c0400785fb0a7e0884103832d12aa0a84372840301d20f4480891192a42262c94b88d8922313dc27a8bc891b325244b346e5840e04d229fc20711b20cb417e9129040e236419686e50a7e1a9c09882fb0b0a0f42484c135252e03a449448f9928e0d82372c20711b2003c19686e50462008c984813507fa598c8b046e5840e236400785f90be217ec19682a1112204c42a582fb026a03a41b086e5252e0cdc3ee92f0826327f409848e998d62e046238c5b2bc6317a46cc00f0bf217ec4aa8207065a175c8948949026a4a5c0f880e906461d7c111924f213616743108d7706720f4484a849712ba27ca422c8d91a21210627184e5090a118a1f2c1ad036a0d820dcc0c1035a06e41b042e38a1a0f92164cb79187a31448448c4a840f025410380dd025a04bc024832d12aa0b24118806726ca00c428982e3249e20fe3128f2485c70374018800f01d217ec4aa82a106c206d452c814e8593003c103840501ba03a4201812d025e012419685fb29ba0b24927808d06d6003c2eb89550672547c17186dd8fd22572171c0310a2627ca164c00f040e446497880e9065a59c44a485fb12aa0a841b0833703ea204a103d4f7079654a4196967112aa1b7410386251e4a0bea103c6dd01220234a9493ad065a59c400785fb12aa0a84927865505f61cfc10391a52c860d8414888f8840f) (ReplayFast.packedGroup 6 0x59c44a485f902221f7400288e306461d7c9278a070c42188cadf890709b219c2483c3f507f227ec4be48e385fa23041e7816f2a9a06541fc9671129217ec17d81f52086259a0cac16f079e59c44a4954d118217c42fc81110fba0654409d2ed0c4a241c81a924f0a7f07f44094195879606540888005079e55342fc801d0cb205bc29f419582de55342fc83cf022200140ca83230ebe281c32c853f878a186429f875b91f64e3229fc2291f1e3e147c38f411ebe3e242aa83830ae2105403085c1143906560b78111081255342fc8005032a27645b5818313ee12d20cac3cf129259c40b784092a9a0f142c380ff261212d4242867082df553446081110fba065497682cb02de0f148a9416faa9a05bc1fc811100ce026c00c83cf12924d94b38883f07161d6c3ee88c1032a4bb41659417249e56fc0de934313f609641a1822511c614fa4fdd5bf07f217c42fc8111000a03fc38b898e82df0444033809b00960f3c4a493652ce220fc1c5875b0fba2304aa6819525da505c927840906461d6c2fd825901fe19c424284b508ae05ba20ec26d0839195e159865692430b2c490469f808a1a7a02fc03d00bd07ce2ad81f289031d3424049eb841e43324e9c74b220103fe00780fe886f10dc8d149c39386271a42ac2b510a9003e00780048d7b1af40024955848625522c1c5830715273e1c28a2693930d9c9e1428b845a0a2a3d7c3670f5d27063a4918e854f0a9c9e949898e922eb24aec2a92c691f9e1c287e68b37170c2cd4195879e20fc927954d0bf62524460819507f226248c390a912ba454a4c4d54d032a0fe4088806701360e8401983cf107e493c2fd88c10fba56fc4a48989135f547c74289af0382262a4d7c7691d8a4e3476c476993523c447588769048126a671c82f302863c3a4d2cebb1f1a3df47e08f991bf2291c771498f88ae12d24c4c9491316070449887ed2a3e26224c5d50912cd26262868397103e1e644afc15f02863fda4aec1f703de076c4b34195907e0654214890d885a42a20cac11100ce026c1d08409078a139c0198019079e20fc32a875b249e55342fd88c1121a097c9b1853b12be2544b4085cf094643d4645819518dd254674287ed12620e5c40a813b104225744a8495f86be38f4674495d85d250fc7fb490d8812139c3ad85fb129259c40888005121a0c8c12c80ff0ce212142e7490da31207bc0fb840909ce00cc2fd894902220a243f6850d072e259c40a923710422544498847d121924c64988ec492a33ea47e98e8f1edd24c676b82a31d29243687a827e91f71fb46c193b505462702460c5ff2a991f7600b91508237046c10247b19e223e441548eb08d9b3b1477382a91d291b16061824901951a96452867112f2152a341c04527cd19d633090508c333c4c78a8f011e2e294c78445ef86824ebc20545e99f263dd478889af1db1167620583f109bf13f4208449198b625a45e044718cc21daa225c03113da274a10fc46f11f63f7a088c21f079e04421efcfc51e423d443668f92878f4e6c13c42919cfa3d2c1338f1a801f003c0759592843f55b400741799a1234045ce8bef0e8a44fa088d215001d016e276805a820f16ac32840a78d4a0e2a007c107001e029c1388273061244ac0868110814f041c00780a70afa0f1a053c107001e02541e385850521003e08382430012003c3af8223134e029c1388273060a492494b89490b39029e111875f020e08c405387ff234a189408691490cea1862007c00f2462041c0078231146205e410f40a7848600248a291e31292137a007c107001e0f7c053827104e6480409a92971292112ca28840307a21b141fe911f0946125c27284908897041c13982710f6104469cd8290814f041c1ef80a7001e04421efc75b06060c5cb2d932c820f263c083831107be041c053800f06020c5460a8c27014e003c6128c19020e086ca4384af18390f7e2598106858f0dbc3ab85ef0ca5041e4c7810682f30dbc00387570b4217bc0bc421f8b560c8a083c00f014e041c18182ff07bd04466138c19058e3092083d119020e16bc053800f182616ac0884107aa46087c08380a7001e0bf417f9680820f041c97e421faa46041c88c8135252e19444a492f10896088c10f89668897446408382790272042c8fc8651026a029c0078c1302221d6c486865488932e1c5c794c716cd041e32885fb020e0c0c04b80a7001e0f7e61380a7001e309417e8c19058f003c05394c7177225cc1a18c1d09de305a083d119012e029c0078c130222003c0538b73182a05a403b81068223029c00783230222257c60d4111801e029c5b98c1502d20da461283230d220ce41a8834f182e309c5dc86d10e8208240d18e1c820f194400780a7095a085460e93190f3e21b4a6585fb184d029e1638107014e0994088857d0bd2090c0048221252e11221e3c2212b6247c2088c0a706020f1c88c80a70622041c05394f728ca4a5c16385890222003c0bc80e90896194c39f84a907be086c238444baa26259a1efcc7918de32541ef8c8e878f029c18882c70b42029c0839119026a4bc494b85fb080a03a4201896714aa0d841e389e6858f041c053912d058e0994854810705210dfe3129164822309941bf80a7061a04421bfc5ab058f35dc083c095014d02ee037825e814f263c08382fd014e02ec09a929701d2)) (q (ReplayFast.packedGroup 6 0x22f43c88413078a238c7898f011e224ffc813936e826f23e43ee809d060604dc9c09417094e551448d444988923e3a48dc31325ae0d0c100822512ad0cd678e8f8f1f8a473c7bf4137803a14bc04e830321c623e435683c50796238c25684a70d861b1c6d08e9d1e221864790864100820fe43038f1b0a663d5c231916c813b02741a8801d026e0d34b234333983a309c5b98c25182a4f045dc4137813a0d3404e82fd066a43049b18223026e0424976836b275a54a46e58351003a14dc04883cb078a27b42eb8259066656fc1ef48fb9e423dbc760964f1f2522f675e8f1d28161352431c2890db51f9e5fe843515cd1e865e28c69125e30e23c8d49b1fc610e4a4d477993d20b623adc6ed0e633ac401e8ed88ddb4e3436e46db9e2e4e347c44335813a1f7436d83348dbb010474e46db869a275a19ac09d06a20cd229fcc9d0b26545219ac09d05fa0d3400e852f21c6591c2eb83350c0e171c1e583c506660f7a19ac09d05fa0d3400e852f21c6591c2eb8567078a1ea419983df07f2547c29f86db0eb61bb2199c8fb0fda24c46cf8e9d1e423c4c5238f0e85a34b844f742c9a71a0e4c79094951e1d027619182d1013a0b241508603056a0d641a0835b0bea175c1e583c5079e54a41ef82fb07f22244a8f86dc85930c8c04e930906de0b4400e82c90be61804003870f068a1c2c3f584b5112259bc3c884690fd20ccc4c942c9803a591c191930905d2175c03b83cb078a3a149d6952905f61cac39996652c1a0cd44b38a33081212d427384690e621ea422582c91eb60e4c6c188151e263c048748f1488973a142248393102a1d9409d844b04d23c4ca0d8f1488973cfc767943f1ea10cd64b984b486670f2c47d83351e350276191836f05a2007417c82f707961fac1998603056a0d042fa90fb013a112c3dc47698db61352225c0670122112a376c03f1d61112e9d6853b04621d844aa86ed04b200c41f7844a84b3053c22984590969027615080670462047412c91b3141e1cb4338809111ce1354018844b013a0fe4069951f271a14fa199c32305f20dbc00e852f23da5a0c30385330ec20ccc06cc10d0646019c11891b30e5a0dbc04893ad01b2259a069ceb11db23c4401e80d28db714fc9c685551d623b647c681c70ed114fe74e8ec51e223c6c0e389a889b715c43f344719f123dec7d9869f1dbd0f7e30c938d1f0a3e1c7a08f8914a63d7a168c2d106460ba41e283cb079e1f7400285d7003a01dc98483df0542180c2fa8605056a0d6426a8891032a0bec0b1866b006611c4204869b134a136c2c9877907ce2db43d08987188d136e26d8b6f09f22eda238c5d709ce0fe402e86191eea3b647c9934708933d041348f1087bf0b441919309078a0f2c1e787dd000a175c00e807707be25d4387834505f62694a0b8163032a1d2c19a84d5130a164c6498b8b29de32b21efc2d106464c2425a83c507960f3c47c85d7003a01dc1ef84d50892102434d848b0b8e4bbc303853308ce0f9c64e85930ef1112627384850a1625c4a09805d070e11242c98eb11eea3b647c984db16262f6c062803d08e10f7e1688323261212d41e283cb079e23e43ee85d7003a01dc29f84090d36122c4d285c70c0e14cc23383e716c20f7c3bc85931efe3e3c7728ebd117a3f121efc3df10c61b6c5688bb7174e235c5d0486383820d0ca0b89310fda23ec2e5c69f1e1d14fe19193090bae007403b84e707f213f428587310b9614fc5b087790b261ea67bf8f8f1dca37f475e8f9b148e3f123bcc433059114fe214842b0e6614fa2e5c5cb0db7136c0b58d3f1812531c68a45cb96de2b44066899c89b71e844bf8d1c89ab3e3c9c68f1c866b23ec49887ed1e423a7445e8f0e85a3019c04d83c507961f7400e82d10bea18143b083350f723c9429d895506b20d04376961f06460dbcab088fd09b613542044335803a0b4430287610c060c8c17b82f9078a0f2c47c87dd000a175c12c8a0f056a4bec15e82a1000a0d641a08225066a19c428381bf08a2263a19ac6e70f5258f4273805d1f0e3b647888f5f0ef23e4a02ed38d1b3e3c8474e8ec51e1e017478942d186460be41b7801d05a21ee4792884b0a5d0b46033809b00660c8c17c836f078a0f2c1e787dd003a4bec1688761066a514c431941685a30c8c12c82f906de00142f986010a961b6c338884b0e1e0d7416884092c7a136447e4335a5f60c8c17c836f0bae1d8432086070a9a0cd439685cb123626bcb1e491b89ce1cc4a098971140e173a2e5c9310fda0e5c40f879913f6172c1fc8a552a3e07044af433586460dbc3b086410c0e4bec2eb902d066a0e2c0f789fd0812139c3988b61123625442e79681140f3274234962a92370d0c48d49fd87f20fc40ed8a5493f7254419142d7a6ca019c9b1810d05ad273e7cd8f4d1f5e3dac5298fa4920f050c4e748f98032439a409d0a90b0a243a3f5c00710950ccea29838b066623e22a9c6210aa63d04788827d1db1188629485730fd5154e2a99403073106564718e9d1e2205be6cf8f0f1e263b145238f20803b04443ee954d11820f3c2fc85f1129259c40b7881302220f3caa6816f032a0fe41fa8621000a17e400e8659078a241a4becb0d086a3262483c6330d5a0f7c4718e9d1e363c440208f5691c71d6c7c28f8f1e823ac42b882692b411886aa68195079e) (q (ReplayFast.packedGroup 6 0x12d20dac1b509220a5614a9046851f570c26a426986d604bc096804901ba023401885130af20f141ef8619139e2894917828f04d21b62140c11100060e344db89931342198c4df40cb80ba018c86082fd26c60d441b5801d025a04bc04681110092030c1fe853701ba1014018951f0a26122c25a836b0a2604441a885370bae3a141a78339218206041028db9033e032c39987e1036a0f9422484a11e3a3dfc7d28fb705023ef2250c59319fa34f44978c0487cb208c4ee41b59a7625a460140cb86fa0dac320864f0afe128202ec063003a03ac031808d06460dbc00e812d025e0444024807701964c2406e85c50ad201743358a4f006206d410287230e560f941fd871080bb01741c6c4490fd2270c4e39569054a4e320dac32306de19ac5278031040a0e343958733112206d49ba85d48b8b0c8c202951f0b8a1fa402e45c586de19ac5278031040a25d41f240cb86de08c417b87ff040a06ec2e980070fd60d1445c840721b240b485491ed0a72032a2cac0e9003901764db8935135a01744d145439f3e3d447b78a531f51032e203842f2d31018e031834d019501a636d84d500ce01a43d5879108924e347898f011e2a4174393941a8a7f101429f40cb80c60dac065801c8a7f0ff42a1446b88361dca031c01d2b06018a032c0f10039018e00e804901360c8c032846b0fba03cc031836f040a0d0400e804901361f74079806900ce019447c80050a7e06fa2a1c2a100ce01a4aa082b707bd14fe150832305660bec15c83df0ad20fb4448446b803a012404d806300ca0dbc220c1d10409087e220846b08f6087a28bc5731e85141e76c8ec51dca092c40b87670a2e3b3a269cc0308722b82266d64d07e1120e36584828913315c21c8af881b30a8406c404b80961cc2222c5c50ce110c62f694750a0d1066568843315990a7e215842925f607bc0fe829e847308e458640db9d0a036a1c6d0c10f9e1de20b7c36f122d04dea1d9078813b5a9497d405d8ea253ba025c0470db9010600385870911007604e80410542012c1898303003a0aec1ad83590d92017206dc5e91c720e6479093bf1e1d017625683cb078a04dc02e80db02de18ecb4480910af10ca676f847b1f650b26396800712cd0a767e18ee71e3e09f47a74297a1ea3232020c3cb00810a5631d828f990a3c7a12cd4a71955034e1a1822480830f3c020804b06061ab404e816f04b20f1406942598f0a438c16b85810402528496b40418096027400e87dd11f20c0c3568041078a05bc1e780d282df1e9c36d40d3826e3a14069816f110e207470c943d1d3905be3108e8521ae165431d816e80834d942a190e30a76160425684a708c608042bc92d71d7e218c02082398872329a116c4110b3a229208acaed0872308a06dc6db026e3ca420992fb26c6034c9c686ed1e2647ac78040d39f223c447588f85089220aa02ecf1f271a3e42020cebf0081012e1e5804b013a3a14069836b05fa0d3419c837b26c6036c08e83cf078a54a42fe8ebf11f608e43ad80412316017206dc04b01a60bf49b18339069a3a1404e87dd052e3afc47d875b079e0f1409b88630822139c02e8f911e223e14224935680bb4e3402e8e9d1e1e3c247628f131e0219840a180a10b760e32069c04b013a0c8c17483cf078a04dc06985ef107903665198ebe81a73afc47d875b01b20e049c68f091e1e3c7c7628f13045a1062048c40b11961042025c3cb0096430419182e90122023435e809d1d0a034c15080db0eb600c409e80d9271a0b244dd8f2081b33a147c98f111eea251c76c40d3809643041918091011a1af404e9529079e0f142b492fb01a60a5444882fb294243048d9800701b1034ea9493ad21820c8c35e803104b21b4c473953b23664fa4205404b81a60d3419c81150136012c069834d0672027495d87dd003a0f3c2b4828f06520a72147cebf10c622f429f8b60826f4c8c26a40d3864604dc02580d2826f23e43ee809b14061ccca3f40d3813a0f1406982bb051e0d6c1ac92fb06461f7435e801d0ec20f3c2b4840b0822167444893e909a617b435240d3a5f60c8c09b80d2832b14ec21841378fba0f3c2b4840b08220ca49f4859d099a577a069d2fb003a3afc4318b610a7e0f3c26a4041a22e01047588f5f0142034a020ce391d3a3c847848ec5008211149d9409d879e1c1404e8303026e1ab42eb83cb056a0b5c0ca4705879e04dc15a88e30a761c1447c809d06260c0c09b82a1003a4d94033964526c6026c08c803300961b6c25684a708c615e43d484e70ed1238e09b82b512a11ea60ff843921ea2cea382c91b013904de1e7813684733ac47888f5f089208e22a6c5330c0d04de04e8137060615343828785000e1ea4b3786e104011ea604e81370606153448d4705826e1f743828345282d1c1604e8137060615341e5809d0d5a0f142eb816f11c515363aa90e30b0a4d8c26092fb0dc21b7c38283cb081258f486c82d70fb904de09b801d0a5e027403b830321c6257ca04854d0a66159c3d483130d5a25c4234918b0af2129c22f8a2f1476250487a913f177925c619a86210b32221c40e83931d62568478847a9813a0c0c87185d7078a05be22487a912e205bc74e4971a76a09a47a18ecf1ea236dc5238f3e92bf00742978951813a0c0c871891b8d5a175c1e58195878a0652471c01d10c6) (ReplayFast.packedGroup 6 0x3dfa4c7c98f168126de7c793c91e3926b604b809500390df61be87608c373f4430d49a19d8a38e476c489baa3e0a023c1c66304bd0ae67908f5104ce3a0a0b7c2b90d9205bc1fe82b705720a841e1878322420f7a3c1c2b9078605bc1fe82b7054209cc1ef471f8d1e226a371c71f158d05be1a681350dc6001430282b90d921d842b182a107861e0cb1d912122b65434143816f056a0d041ef81a721911e0e15086e308d20ae413289a10786175c85b8e85056a26b44db87831e211b8e15c86c90542175c1e186e32242245c0c38e85135a26fe7888e75071e3d02371c2b90c0a168c13283c3000a1b243b085630542175c18a8359096a17d450788a5135a28243718f8d2a3e26ba14fd3af053d1b8e1fc850f0dc6115ca79838a93534b643e54783a6b226a43c1471f95d21c7c56d42b9869a0ae2220c08120d1074e220874b03a6275c21c8211178a26fc60441d383a62b524ebc43916dd2446488861a939f1e4488f8d76938f2d744f58ae293873abc74a967b1d6126fe04094c883a72b8c56381d315cd26ee63584f9178d0f1e18283c6936f3d7c9ac8f0885b3429416c49af93423a144d68ed91e22285c7ba49ad92864e3474e8d9f1e1e3b145238f1293574e344d149a9824639d2097c12f07a11b5e29d86d6934b00ec0228e5085730ad415c49a39e223e3c1368e7492e330a461f8c5725d22be24a1cf21271a3e4a18dc2cd0b3d0ae615c831a8b3f167c854493b84f20c249cd475b8e5a0cda258c4b11e210c6e09a831b0542175c1ad835906821b6c3ad8315062e12d41e884970af224d23adc75b07a11e862158429022e56623adc9350af2125c4098d770eb6180e21c87a089af4f247c2411b80de0bdc08d432d892e447a18dc31b0bea180c1ad84ad0ec2128c257804f068200144a18d7704f222941918891065a0bec1fc81f502fe05dc0bd848b1276472cabd84d69287128c25784ad1276167c4b8431b895e12b42519187128609e418d832293433a749ac8eb08617098c185825e933b394c73a8e730d3e3a0a18dc31b25b5266e78b8faf04da39ea49ec93d2059266678d93c91f19264e78d8fbd04da39f24c7c43308722ce24c2c43913350cb619682fa93031d2c3a2874f1a8525fe0898a2c92e343ec4d546b38d663a849178ec292d310cc56f495fa6760c8a44dc7491136267a4a8c38f1da115d62ba915a8d2f300c5f88ae10d2e2fe24a3c6df2d4d24d647784392d11246e286855f0aaa3f9248bc98106452436a398c3e9217336c5aa96411a7123e610c9256829b053476648e386320072470c72b0e661cdc05342dba5f6404416d48d786020072465c6e709c923065a284f915b90f5e10c83d6917b465c80b854a914b37946c18da091070064a3048638b724742340c4110d02102a428d4f510a105d607680df02e921164bd8a33243520f65f88d0d09e6344a24acc15184e305c60e8c21092a307a415d47318311fa656b843517a51f7672d8e6f05463932196c1fd009e0cb2352c5bb0d491f3e44180b08f5739ec78b8faf05ce3e223c2cd831d391de67c48d831e2d1da656a8b01125e2bca3adcaf52d222c02398d0f515e91c7e34893fa8e0b4e0c5218dbe8dfb51cc58446ed83fa0cb2372c43518351b7622990b48a6b316c61f8af911ae31221cbc3970a6a1eb236cd0f5187d1b1607885bc8d8708641078ac6869313e41a446a58ab6353412042d18c4a0b42343c0ef009d1a061f3850e8cc700840df464f92aa02ea310c4f7242101d61dc80748bdf484c4f545ed9cbe396a289c513162917a6217811723c51756072871e8acb159487d42db8c5e0b6a170c14305c10b6e08c82da8b8b48bc72d457d8afa594a2cac0b50df908ee00f8021047619320dfc01f037e01ba2bfce811cb60aa4726456987420394027455391c242a2292c6870a4a1a022a6c90d223d14fe27e96268a2710d464f4335873a0cd2283c6270fc1130603791e289431844a034491819a36ba225c10d29e91126313842888832ba421c8c0e883310e457f43e5a1b210b21c6c5410a990cd62848410853b34742758d16845b242c11642959c663c8a147c573275506060c0827d886610e45a741d7908a5a242c9802a83a7164c29e41b594aa143a0bcc435191504be216911e81cf075c0e9820481370ff41ef408d8bd2036c71c8a1a80d3106421c966a803b0f3c00e405d8db23d3a00ec05d06260f2c00e40658012364c6ff827d1b41010631d8fbe803b01740348065003a04b4097808d022206d43568049018601dc12484ad094e0f1436180dd013615a40738031133215e402083352d120a5401540e78a92039c461857881373a14061824902220ff4202842b2a3e0f940738449208e00c4283813d008a3d5419a844b0aa61fac372843302f101a62ca8065851e0d3400e8049013601740da828f00ca230425683cb05421ab436d853f053a1354034863b07f60d6ca8f968885af0754220428f87961b1400e4281987e1224a3941b5803a0124033809b01d606d402e4269909659b20dac01d0092019c04d86c706060b5c26080b325ad01761e5805c83032d8c21a8d2c8197011489a40638e66599202ec063003a03ac031805d21820bf49b1835106d60074096812f011a044402480c306720d3c9ba80cb01ba0a0401885130af209a41fd848b051e06d40cf82050302)))) (q (q (ReplayFast.packedGroup 6 0x5fc0d9846113e505fe00f93e314aa5a3206bcb1109d62c5a03fc17f0c92192c2d08563000a035c2f1930906460d3c19c85f101fe282425188cf00fe143c10f83c3044d08ee4a88290844f1d7428785d72c2e08ec14881dd05be020427c8a3081af05fc1e1817f0c92192c2d085630352001416a80d706de0bf42f880ff112223cc1b0835f11b6245a06bc2d50c921624191834f067203fc32c807f2cde175c25a84690916139c20283f90c320f7c47d87ed0512089c06b8a070546127a06bc6e3059e035a16ac6490c96158c0028243076e00242a582d505fa0be4479836106be272a16ac32304c24cb41a793e305a9178e2b1824328ea0edc004854b0786178a24fceb31d6a294c75243b7848600242e4864105f215f211dcc5b18aa13ac516417f84760c8c1e8817f096a1aa41db8497146e03fa0bfc17f093e08ec19183d10352001425185f10bf222441a186d707fa037c076854d149d1b5e821840905f64364409444594463e4a1f7c8791f8105fe0bf823b122e06a411d836102fe0c8c1e882f90b0a001425a84970bf2111407f417f893e08ec19183d1035200142518361091617c42fc889111fa0bec0fe817b02fe599c1f783fd2382583c36b43ef8812013c018895907de1b5e36b83ba91fb0c8c1b783d10352001485480730b0a04bc85283fd11fa013c2e9449f847610140278a270a160c8c1b783d1096a245c1db849f2152213c0734a2787a2001451384e707a2175c2518b6907f213f42a68d77147243d462386cf188128e687a8545188d28de4a48670944f0c8c2fc85f11122245c25a850f0b0a233c07f423b87a206a4002836b0bf208ec1bd834f0672493c4f98a270c9a4f8c0a68408847717e41b583d1000a0dec1a78339249e27cc11d8a26945b1d7461b8a2d18b528c667a8d3d1e6e349a516c2150da21512513c9f3092e599a498c9311341288e76c8f75268e3c422e5d22f0b963b1250ec9310fda1a7c9178f0e85ab0ce417e804f05aa098400f8021282e24f250bc1810cf607fa465c8e111960f420d4c5ff069a06a2509c6252b31026e2ff809a941f0ef42154a0387c63eb24f1c21723c2049a2c1c25d22ca43242c140d793c61d2c06b851a93d32bc457c8af516022bfc348821b2639278e594892f1661243e5018fac9197243c49243c7a49e18941e340b7859602da081c3f91196143a006c77b001a021a007c00f0205045e08b92908dbb140436e45f78bee28da490c1f7124125fe4d6956c856b173415a48d785fe235a4b4c00502222a7a4afc0050222278a0a4c383029106e600f81b880030dbc00047ef84621fba2acc7330ab1033e28180ce91d70acc47542df85be30024a8c1dd180213b40668d2125ca34da305c60b0c1a21da46ac4ed18c507fe0ff843911a924ee2b18246926b209c4ac491b9a0248f468745878b460f142c348e18b460f442c2827890f33e34771869f1ef9209e1da89ee8fcf534c64e46fb87a240446bb46ed8fce10e44b487e6835b12d41918183003a100c07680df035a257c1e841ad8772125c0d686d300611b6e36d887912850bce7748f8302863ba41798f928b0f09c42c346c38812436405f8a33268656fc01883b525f51a5e1fe88832b2905be0e080ed01be00c409e82f302dd18ae5e88bdb12b62b5a2b2d473170d136e95f94f508550ece14a89511ca90b3e10a86c2856b0b3ca7a41fb843253f20d7c3b30c5610a2060c1af018106a60d4809b0542238c1fa840307fe18141ac86c90d5a0e741de89e909b61ea4131847b126906a60d4819d0136159430283ff08060fd40d4818705420d641e4839d077a07ec95384db0f420f8c6bb861a83f70f241de82b5030207ec27c83e283f71e440c087e7073a264c27a81fa8beb19844134565862a06a2194c3291f590ad676f8fb31f5a11ec37d41bf84e609c4184842d127623820d4c0050136159c1fa84030bea06fc1918891056a06a417d83a10dd906a60df801d01360c8c1ac83f50f4215942018e4705d20ffc15085d7073a0ef426d87a904c60f8c23d8697235e071c7268e9d03523aba3d0c42d21521e82483c97f0c4e1f2a470c429085601acaac41bf813606fc1e483cb04f106fe15a809b04e209cc509839d07ea159c17f8359068206fa1f1cebb1f7a3c6c73e83e31f31136e73d8f9500b2136a3d4cfc51e423e7c74183e31d81136e7d78edf1f663e8475b8f171ef6154448342639ca63a547728edb07c63b120dfc5f50c0a001415085d7096a1d841128b69091a238448d84db037e152c224895516c206043658df30d2e13e43d441bf8486002429d9243119e06fc13144db8c0a001415085d7057a4bec12a8b610302283c32c84db10f219ec27c869689b73f147b78f211f3e3ea42aa84da94270ef404d4a079cde3aa40918f64940739f40918eba93fb3ed477184751f8127a64f48fbc92bf456c890895e93d339f478d90671f31246e73d8f171f2a54947d7419782463b047578ebd1d3a065ca15450d9236143479585511e4d26be0ce801c90f31ea40c0867b16c105be43c8f10813705bc0ce801d04e227a4150809b02de27a40ce801d04e227f413282a10bae547c4d7899893fb0a841fc82b507bd026e15b809a91c70c5c47149fb88a6053a4f7c97f085d27a61e2816e93bb3b146c18ed892b300c44bf895893af3e3c7728fc52cf6) (ReplayFast.packedGroup 6 0xd745b4817b0e1e0d1438382650352175c00284b51d0a01fca8f8589078616a4139802b0096052caee9253121617cc967817f127628241fe80f30ce2115c30c80331e6648bcac0844482f7009c18a830f009e01c418b835d16d21c3c23483450e0e1c2c37782ff04ca06a400288e11d0a00ac025817b2576249492983c30b5209cc2f992cf0ef2152c32c817f07fa03cc2a18619006608fa0bfc931038e1e14758417b91c2128c13285d7000a46c42f988a50ef2152c5b0812f11b618240bd8589297105eea44871519ed052e0ff814b00e7086c039404f804e0c5418b804f00e206a41c68265000a05eca8f877900fe07fc1e1893b13e2171c214417b804e0c5418b804f096a01c4187876103520e34132800502f607044528e8500fe012c49d8579093219020bdc3f927b6143c4bd921b0b92125c52683d0809f128c0bd804f266d04be4c784391a09013e03881a90a5e009c18b82ff071a1aac1878761009e07e41a189830ac604bc86c88ca809f01c40d4852f004e0c5c17f838d0d560c3c3b08315000a08949ed836d1306158c1e8812f124a232c1fe90a5017e2154027852682f701c40d4852f004e0c5c17f838d09461aac187876107f2142c9ed836d1306158c097c925025e09e20a5d473123504966888d13167634344788bf080e7086446e4071804e16bc13c80270b5e0f442c280ff078e2524b3885fb062a167c72b83d10b0a4e7403981a9000a447c09790a525760ff41f583430ce2089402785d30a4d00ae0158f8c80db171473a404b80963c4476c8e2f1ee9012e91785cb1e4100ae9178f1a804f009c36480270632009c0d483030626007425683d1094e4044015806d0bf606a40138313003a12b41e884a700560c0c808804b00db35dc44d404b8352009c1818313003a12b41e884a70d8e00ac808801d0caa35dc311951f0a6900ae387830320221b1c189801d00560e346bb8779050222944e783130af2133c231845f115608040a5923f125100ae01584e70caa1cec31186252af61b6400f807100da4bb42bc88ab01ce2954adb402ba02200746bb4027935e00ac01387250e5a1cec2ba804b024a0c4418084af03590496015804b004e1c94396873b0aea1c3c1a8832305d201fca8f87ab0dde0f4400284a3139e04946bb89dd0c02189c32c816f1cea00dc222416f9b060b8c790404b804e06a4015838d0e4a1cb439d857507a2012c1888301095e12a40cd86fb05021de43c88579084e4672025c02700561c94396873b0aea012c03f41258636204a03fc3d1096a123424b83b10af207fc7d98f171cf63eac7bd884d1f5d012e015802703520e34392872d0e7615d41e883a70e66175c23484a3024a35dc3bc81150f22108c03f832305d20bec0fa817b1082119c24584e7080a142c398804b03a603342228e4d0d660b9c74e407f869e0ce40cb4027935e00ac0d4807f02de12bc254817f03ae0654231845f0032009c0db835d0a0603cc8e9951f03fe1a6a0ebc16f005612bc188830100fe06b638786fb113505fe0158311060212bc2bc82810e161c1c37d894d0ae905be03f80050e160d44383832306de25d41c5407f805606a42979647071a01fc1888301095e12a43b086ab02de15e4a8f845f0a0a41fc1b0416f8df60a0203fc1a90056591c1e8807f092e12d40d4802b2c8e0f4403f84970a1a0e3429785d7000a11a4242837d024a35dc16c8779022a1e441da817f07fa27743e5816f03ee220c34b84670dd6065e301876882ff22942048a3311f6287421283e703820c9c1bd8224824b06a4015964707a240442a982fd068623f203fc1a90056591c1e8817f00fe101410f81251aee12243bc4125805606a41fe9647000a40443d082fd03fe06b40eb8fae80ff00ac0d4852f2c8e05fc1e885d71c8e04946bb819705d20bf4984896b11d20b642bc8779088a315c4b88af916f630fc6c1874304f601fc10882b0832f591c6bb8323069e0ce4199966f051215e42444125809e06a400294752022167c039939d05fa213c2e9902d0da60814455812482ff0f44002848b09460fe4202854d009e35dc3bc8791126a1f2c0fb81fd029d049602786c2805717ec015410397fe10d4575402b935e00aa03fca0702464bda015c07f095206a403f817f0b42192c32482270b120c0418881870786066c16a802b03820d0cb378e85133a11c408189e90246049412481970766547c2ec84cf0d560f820cbcc591866560461f41039d0a253442190a1068e15e4a8f847d0bb24ef42a1402b800a06a403f830102fe1684325864903360b540cc83c30ac6089c188836113ce0f64479854b0cda0edc344946d0206138410f802b0476065a1dbc36106da16840028851108a15e4374850f005607dc148819722a6254216ac24304c215f4004885500dd089e1808311050d081e5838b09162e13bc58a419784b232320bfc07f0332066c25484af06020f448088311030e06a4002817f0e4a1ca40cb81c10686143437d966f13d21de44ce8123040e101416b89dd2a3e01b40b74207938623ea0cbc07f030e0c4418084af0952066c0bf87290e4a17c40cc83d1202218cc0d483610a1a1bec19289e900560ecc10382d90a7615ac231813d1106391c4eb8779032e1eb473a420790a2081ca8f417f8bf20f440d480050caa1cec31186252cce007c010864d25da)) (q (ReplayFast.packedGroup 6 0x5ec200840501ba0394018814f0526517c16442f3826a09e435e8a21026a09e412982552a424a5c35e956d061e0c5c13280dd01ca00c40a782930dde0d1400391b31b7e43642da840701ae0ef408e80db05ce0b6c31d82030bca39dc78988930072584216dc2db1e3d0b9e78b8e7b12323e5206dce7f1f36016406d4293826a0b64a2892970d7a04441b089670ec20a4c16685d928f6152a00dc01b12f50b8ea398c94835b06b4036946f245e24647c242db9d0224647ce42d98e5a11fc8d942d5929614bc37b42c987a212d445883b911e90ac601b88d88503143c25a8459243509f624d88c2847f155c2a78fc484771e2c1dd40958b7655aa044c095011108860ec951e81134bf404441d7a6124cec1dd419791aa2f1a044c97f011105ee386837c81130254044416f87ca0b6a044c4b30622088418a80890272043c0859099026a12bc088817b0792478cb1d83c329ea05bc84b88431e724e341ef8ec507f611e4148417b84420c540448139021e4a5c84c81f1022205bc6bb8301127105be764882a81130c4409a80e5044204e4087810b252e42640f88315095e061c08880890792478c0ca963b2c6e12a4a7a89ed027a0c042bd816f032e210c341807082df547c16481d681134a5c110909903e20c540c3811d060224e46bb816f0a1a02244df416f826a100409a83f7095e100c94b8221213207c418089391aee04e40878199022204741de816f032e0ca40bd83612382186a0b7c16f1e3639f4ad58f4a82f70d142fe817b0e7102266c180891cb5089e27b84f517bd080e2a7863b105e35b20fcc4d1080d07ae2b08fe683af22e40da4197904624320c2c2df09da13dc66b8d331a4220f4308869282f7208c0bd84f70e6905f65ed911b192505ee6218177a2362f120b7ce911e6a3fbc48c900082970fdc50741379a0210cc6874125a7120e2a08dc4ed1b850386a398bd081bf15749f840db9cfe3f0ca7c8f1c81af283478f854f1e3902d63cf885723be5034a5f40999f223f1c7c0869f1dcd024e7c8922f1e3d01fe4ff947080ef0d1c038d0a11ca50186019920100ee0a1c1b7809300c2037c0028033260e12b433584af003a128c1af840706ba0704038863308d219443b894e70b420d0c86c81d100fe0b5c17d871711a616d41f6813d1d0a0fbc4ce82f30096026451289c508ee3b9a04cc1c11342035c4e280810961024e01985bd00c101de1a78061895e128c0388033000a01dc39f87230e421c943af8061078616bc2d085a7050e02644418093080e02d424580db00fe080a06dc53f09b20fb438b40938186139c1fd84fd2d6a2da428d886b10de42743c690f501250266019949d0066104403b875f00c2169c2d087570e421c8c39f84af00e200cc24284fd10e60f4c04c867121dd02665b48ebf0a3643d4434885f1922325c8eb8bd08127024c6d78bef250a2b72049cb3f250a340a047c98717ed01de25784a300e200cc00280610b5e169c04793e300ee0a1c04983610ca61ccc39686252a265664a8e409393fe517a03bc0c304924f8c4418005128a0bf40c2833906f6194c81b89f313ee01dc322408f8066104403085a7000a27dc32940718066553490184ad095e0a84234803300c21dc4742834d12860c8c1748687134217b401b80db00fe01c4222922f0726525c787407f8786024a038c4af095a0c8c01986c50b4e1684251807106822da41128771000a0d6c2c482a10c6611a415d80e102ee0bec03f82d1231207dc36a86d3080e114c38b85b501322db4040808e81333efc0f58f8c812739ac8a9811903fa478c17d4071856601c2047c8c1229a5224407868f10e2271a03fc36f02361e0c27e848b00ef0534203407189be4fa443940618ca200ce03f84a3094e00cc1e2817f004e024c047827104ee026403b81a90a1a1234132830f02f604dc030951f231615e438784051156126424d876107f222944ee864100e204944ab88fb08fa1fb2092c76108520e2c13e812f16c2285c24140718db6136c1ef4061891a04dc286817b0bae00140a58197047206b402584130c7e0704038872d024a1bbc0b78f851e823dd403085f482df48bc787866102dd049697d85d312ce4b3c97640718382175c00289ef085e05f407a81f7029e126422c8071024a4cfc477417f804e00cc13b850d04e201fc319848d04ca0f140bdc1d702fe28f43dd87bd0eca1d9c0bd8f9b20f23d320bfc17f1e39075e7c28f4120f220a444393d71f1d04de7a38f891e2e3e5409b8a3c83a7511c78e41b7a8462c5a0bfcf1302fe3c020d6cf1d245e3e3a0cbcf93245e3c820bfd42527ad01fe013831700fe009c0198099096901fe013803300fe02640d4870f04ee14342348265061e0bfc1a2835d044a2294025817f0f9e4b7a0bfc02b081243640bf407f804e0c5c0d4807f00660f140138093011e0df413b850d0a5e0e34234827104ca001418782ff0ba61aac4528779009619040e093db032e00ac0d692fb259e4b7c976817e835b13e40c0419789ce0fe40cb842909b61d6a0cbd0f5025d05ee2cb93d70a2d01fe013803304ee59c44a483c508d2024c04782650352001418785d300fe19c4242845508a200c4967817b11d6037c4b3417b8a1a252420493e912ce0704025407f8bf203fc4ec858680e3588c425404f9ce24f32019c027062a0c3c0278071062e) (q (ReplayFast.packedGroup 6 0x4ce3308143106504ae2568097812e03541a88bd10cde21d440887532ac62b5a06acad7010e10e45ed96730792009a04bc11117b61d3c5ea8215012e147c43a881106a245345e8409782222f6c043843317a6056c08784e9201e2f62043c087012e12cc5ee4097810e025c04487e917a62b5c07e821907d60fb40944087810e2d9a04bc4a901a9021e043812b17b9021e0438bdb0c460f941dc8bd2810f025c56b95cd087221bc043878d07da4a1204bc215022204ac04b8bdb17ba2ee42c9816d04a22f4c08783b1237e56745ec84a317aa13a409942518e9e10cc8ca89c082db2f5c06a915d28b503565eb86090826188c3178bdb17960da43a780d508722b5c044810f16ce04ac04b8bdd17721a3c2c995e927f614f445988ad074e216c43d959d265e12ec5ec40d597b60354347808715ae02245b3947d012e21b45dc88af0b26267a06acbdd01aa2b5c0448b6702570f841ec40d597ba2f6c0b684b316cd021e043821117a618bc5e580fb0c462f6c3a4860912ca2584a3e94072c8221a443792570b161f6c3c690c30eea0b4c09580a10b7600d402b80d5054e1dfc3e387630516094416e89c8810f2f4c3178bcb01f6021c1f582d2810f2d9c5e9862f179603ec3118bdb0e92182410c84a917ae537cb20886d10d221bc92b858b10ae1f6c3c68bb90eea04ac02b8035010e0c243bb8bcd0eca0eb490b43ed84320fac87b803501fa1d2c304896512c2537c9688869014620dc210805907da2d9ca35808117a203543bf876302ca0fe43d7925e87f32ee41828bcc87db537c4368857014600d44b28961095212bc5eb8bd50d1e03549ca877e87d71e3443794de87c30f84356821507ca2f6c0b6843315ae2f4c087800717be089ca65813310da55e48df8857074e2f5c90b830317990f9608886230fd10f86a39831317a10f662568bd4812f025c39d802c878f0c3c5e8416d842a1d3c304896512c210e4ae6940710d221bc43a87db106e1e3444e86470a9e0f1c0b68bcb0c5e2f4ca0792d11b824a1403e80a31aba1e0406a416d8a9e10e410a836901f61dd486182d30256015c2b985bb006a02842cc88810f8e1d8c14592dd02da1eca1e3c86f0f1a020492b90f7179618bc5e943b982222b5c3a5946b281e2f4404083b7861e2ee2099c0890266025c00e41338c462f6c3a7808916ce085428d886910be21d4408810f08461ccc09980e5076e001c5ef43b787ce2f641f583d312c61b3c1db84c517ae10f43d241338266088c1bc8bd082b7056c1f38bd90772009c5ed874f08722b5c044960d2cae2d9c1d38bd7042a146c436848f10ae10fca5f8bd5095a2f721dcc3e717b20e741fa8bd5077a0f24b068ad708722f6c6d3967317ba2f7c3678a2a82b71f842148ad708722f6c1de802782221fa43118963004e2d9c2578bd502b6139c274822717b217ec03f962682b712cc5ee84a917ae1a3c3a584af17aa188c0888ad70432234443688af02b659cc98e8bde876f0f4c1f38bd90d9e4a2a0adc5890d75009e08887e90c462b5c10c815b004e10a41e983e717b20edc5eb84a709462f745ea84e911a243d44348bd110be47cc19c8bce876f04443f4815b004e1a245e583690c4610a41f38bd9085e03d456b8bb9010208640b595e517a21d7c2218bdd0e9640ec8ef85890f361e74b39911310a61dcc4538bdf2642175c99784c31ded009e5dc862302222b5c1d383b117ae11045ee80271b4d056e08887e9076e0ec40ad8bd6876f188c2d7924f17a259cc21483e7264243d20adc1110fd2188c2d7924f17a22b5c0ad8bdd076b1a748a6439f89ce188c4b183b507ce102495981af073e1b9a1dacbd9264213a42fd833517a9022e044808b00390ece04491fd06650e4e044801d02710dee04484b486db1d3ca67435f81120cce00e81348653166c5264149845e0522193c3d3086d0c6e33d910329950bce01f823c85cf172434a42db822200ca164c37b11550a6e7bf8e7304da3c3a14acec51dca09b4729429385f20972140ce9d1c9a09b475e41b580de1ffa0a7d5691f21049617c812481b74afc3178900814f1c8cb43404f8ba20a6a016c30f01b616c44bf80db04e6044402785630b4647f494b952101ba0394074840507fa100c0a7919b0be61c1c385856301120f0cabb802d096a001c1a287eb014e126410f896e805b4cdc251802d12561762016c54b005a0a4a0a7d66d2932259a027d1fd01b625fc02783c903d616a41398265011204741e181b50a0614241fd84b5000e0d14b3288b926ea12642ac814f12dd06d60f582650529013e4bf80db2a4203a41b080e501ba09cc1328089023a0f240f583c32aee0b241fd804f036a0a041198030809f11a402742c983d60a5608e951f009f01b4738804f11310a4e25a84672d3d09662018d18830b02cc949414f9da2395402b814e82fb173c48f822704b1053e14a90731ca9036e0a782ff026a036c200892481b7053c13c859f026a55b4187826502220474161817b035a100c1fb9579030a1bbc1a29375073a036c16d863b02fa1cf4ae989191e16080a0bec17d1e71061613c859f026a047413281ad07ee55e4201817b0586090c187811106c247041ce80db030a0b6c31d8e7d1e3609d47cc41adaa3e14340d6417b85ce3eba0a7d56d061e0c5c04481110d7a09e409a92972a42095412982d905e6) (ReplayFast.packedGroup 6 0x1f7c3f89325094e319a197c44b0a7207bc166424982120434096810b0542021415f844b0a7207bc12480571e9a0b3616682ff12410afe13293791aed092608e907281c70474ae74085825a043408e80c3120a574c12482bf2b860cbc854873d00b2038c01c826d0aaa09d4042863f0c761ddc8ab876507223e9c70c83f71449038e0968249021a0cbc854873d120a0afcae1811d1e3e3c2431d80e320463c52197c12d2ba6241415f95c3023a01741978f1f0c76153c26480371d890cbe08e8700857f0024124812d2ba6241408681ef03ee0474260805d00ae0afc1df873d07ee186401c8267010a1ddc3b2941b1ec60a947d342bf801204b4ae98249021a07bc0fb84c100ba043c08481fd02220474512803b01ca151c78f86c9078642e4b1d96370e7a186440a89ed0aee0fc43b283af091a27ec1bd4249801204b40164065a52a371a004c2490796368403282bf1bfe1554356800904860dbc1b58d5704f20c8c0c3838e80cb09241e48064857f0f24124c2490186364c6f28da10bee529470341c381e253aa082c42f0dd9037e1e48d7680a7155c330803701be413478186f50de220540298816813f11f402283810cc2050c21290d11362032c37a86f1102a206c10481c30276225ca1f944526ce05a492a86910ffa20043fd87f103d2225417a809f0b6e3592052c04508fa037a029c69f2cf6082409d9445034650fc3308143045e11f40228381020a0cbc2dd887700a6109c2b6893680a7014c0528762820b1a441b38169028608bc02283810ffa20043fd87f1115e07a444a922927c204142b686350b6e0afc30e4455ac0a358a228c26b2ce911063309146886f0e740304427a1da22d49f0402597562e940128b9e81bf037c9bb44258aae1a1489390d08847048c01a877d0f12020c005906485ef0bdc49c4421886651f220fd0a923c60f420c9c081032510161b786a909fd0fe629d830104c1004602c8010840716e4101400d80861cbc9b8800d0f850fb60a1866122490b361229144810f13c404341b58e6e06d2011c02305990ade2a482b683f7013c90340b780d602da028c11100a106e610d8b69011207ea00bc01703710f9613286fa872f153c1cb43b98d4626a21b8c74514310b3600a8826856f14ec1dc426996e60224576424787ce1f82119c5a9048d01461f28371135a00b41f2837100a20eccb2e8403135a1b8411983fd085a0adc16683ed07a2127413443ed897e448215bc3e5251a0142119c60100a30f9402882b7135a4232028c5c9149a50242b3805104660fae20283b284673ef47c68f1b1c32207c3e289ad285639f2028d4090ace139c028965d1e61014627394090ace14bc1c685c9149a0f941b883eb023a08cc4d683d1026a00b41fe842d238208ec10f83ed0a9a0eec6bb805087db26b42518911144235da11dc49704750faeb2183e5a5e20eca0f3c74303cd0f862e18630844f009c11384f919550f6610e8a3487ab07fc27a81808023028c01a81230022520a1e3c5550c7640ac4ae43b98d42233a1dbc6cf09d615121d6c1f703de076a1cfd34f14690046410876500b2105400883ac872709dc00e433392fe06a2143c429056a10aa0f8d491081506b666e8d3b1bb62d5a036c3b3073a1c2c38380c300da14244d6811d000e0d44124802d0916128c14387eb11b61a9c17c8d77035a4a5cb0d83fd08ce1f84aba406d8e1626b4256806d0e0e0444016857480db26b40f8405180a23a14036907328ae3c420d5c60f086606aa149c72b0e462554149431d86a20c8a184c057023a559a16ec271003905fe6ae93d721a64dcc41c93b882db1e1c832415b82220f240bf40e9811203a4199412b8da24792025d51f009503860a280370ae21d94424860b10ee434c22683d5020a107a06ad2d72bc101860888060812f3c3c5348f3e810f06947974027810e2d9c0448ad7012e009c21c8bda812f021c5b3947306222f42043c0d517b6025c56b843901c2021c095831d17b904ae06a8bdb012e2b5c21c808728fa21d44088519078d025e043830f02b605b2043c08717a2025c0ad9472812f03543158087977203545ed809717be1d1410a808702560b7456b843901020c245e981190f96403c1e98bd926421b3c26581e3143d0c2604b8bdf0e8a503a16ec12b054f088c122c10d072504ae0958bdd177203545ed821517960a9c56b815b060e2f3412294bd10da1fc499a84a717ad0a9e06a8bdb012e2f7c93983d882b703545ed8097010e10cc0ad412b977203545ed8097042a021c2c9812b17965904308825115ae414c0adcbd302b6043c80793208257061c00e809717be03545ed8bb90b26085418d8bd50e8a04ac43688af2bd2128c5eb412b81aa2f6cae6909b15ad035604380d508862f7206ac02702222b5c319809717be03545eb816b02561d1410a851f10da215ca5f88af1aa21a3ca24945b039635d498e807d0aa24f5c0a2958a82570204a7440278222021c4b180270fd20e840ad8e6b12b2220c1cf40d5812e2f7c06a86a9179a1adc5ea812b073a009a095c0d50d522f340888ad70256535c1db40d581aa04ae088808702da009c3f483a102b60ec4967812a82db51ac5e8412b81e60e7a06ac08706d61d7c1c586cb0946025c5ef82151be62f5204bc09706a22f4204bc12b17ba025ca3980d502222f6c251866717ad))))) (q (q (q (ReplayFast.packedGroup 6 0x4c640f292248203099403280e1198a009458f93192d2610d40b18cb9199e1aa431183b105f6042c92740e1a8e6019408085af01c22e4c66d8025163e10d466786232ce60ed487a8cdd19aa13ac1d88cd707ce5ad2080c0e11726336c3a68025163e085c0328c29229a51ac1da90f52bca02040c9880f086a335427381e50f1e333c09383b10186071c8a983ad17c90386012914d101e21c458f821700ca336ca398435199e188c2548cd50d1e2344a4484e70b121954b3992b519ba13ac66b4065804a2c7c66c80e112b63312020c589049100964bf8003826e01040018c290222315c0448b7b042646dc40788710ea20094411851e804b04348e38bc12392254c62a400380060104032821b0ea24f2c4078871004a05bc08089eb19b905be0208065004a000c9e5880f10e2086c3a8851f086627ac6934025800601040e6806502de06ac086802528e506ae66e8ccf0bc206aa0b7c00300ca26b4020810f02de513c5f2416fa796086c3a88101901e21c428d810d238e472415f40258866471c5fc400384de08ac0128041000604dc032821b086604043a880cf060646dc407887102de2fe44a98d2082df0d140b7426fa8e60102115c9ad25f900964d692fd0112010408881cd00ca1bbc10d914d101622bc406889d06f20e242c982c3101e21c43e687511fb2267c38e868b0d1a190c2eb85df0bb636f4b2b80250456108453d422ba24608a4115826e8713164c10d87511fb2267c38e868f0d161a343218a93152a177c2ed912286f3010403290f528e634d42198007048e3492161c283008104c6027813880cb0104a3980410222000c09b8cd900ca04341b991c72d1101d64d6856880cb044403a8cf300ca02240888bab229a202c45787f10f3e1d4c14384a71a724c94348894e80cb02240888bab02d245344058857101e1d4c086821306c634bc87a8065242e0e9c97d8d23083607a48e381c5180501d6088914d101e21c440588570ea6043487a82c31a46471c60189531a66001c27386df2572044408691c7180626b4098914d1016215c3cf880701122eac2c78d3906f234bc03a838901ca0d7a1c4c03108b21e8a03ac25700e90de6109836302d6366ca5f81c508d50b0e04481111756577497d8d2f074e52fc1818d38839b01046388111194e1d44801880b10ae02245c48111194e0b0caee8ca3039a199c65442c39e7251ca0e6d5dd25f6328c1d39217060631ea09bc9ad005904064d68041022233643a880891726084c0018379101e21c487a84e705862f94a63895319ba033c66b40418006010424f8089173e0c4c662810d0222343c10a84b1076e340409b94bd10da21ac42b909d060633ac0448b9f02d20d9c0888d0f042a48142f08d13019e34342ed85df0e9e297c52d84a7238e342c5f88f33242e05841c481a52a920eac1d484470f6e073408081550edd0ede1db862f2c1a0e9c0678d0d0222343c3a7810d2bba471c6858bf112a621b41818857242e33aa1dbc62f0222343c68985e101122e7c10a83b7048e3432258c041093e0c4c25841cb8bc24632020c04102224304070ccd9069a31c41a7835117ca337419c85e1125e32f2020ccc5097e342c0208c3f01122e7c0888d0f0e92164c29e83a725f612ea020c9ad0222343c3a4810d14be296c0448b9f023a0994070813728a204d431792fb085a0e9c1fe900f07f614f4799804081c308540b5868f0e9252f4afd923b10da21a402c88af106e05ac34782152bf635443a4931728b6072c91d865f0b2200dc0709482897f26b4aee802d187e12ee0888d0f1a0202245cf821504a112c64bf8c8c893f34448608cda893b2b8421a8bf882f305e4584446d8ab6359a17bc9fd05ee3b842368ee8890f121c1c5446fa85600e49e242f793fa11bc23d8fba8013002417b432980120ca2016c0090059036e00480da824b0024092427d801209f205dc0090175126e0048582891f00242ba448380121e0a23cc0090c9d11c600484c088cf00244b644578012198a073c00901cd0b5e00482d688970024425442780121faa212c0091171105e00489028403002410043c7801224e2037c00900dd0eee00487ee819f0024067438f801219021c5c0090c590e06004861486f700242f540b1801202c21b7c0091b950dae0048510865f002427f42df80120e2a102c00904090b3613289ae8237069408d42c1877a101a15fc2df09da13dc27c8d36855713e41079259213e467a143c21324f509d600484be849309944d78d76825b4bec51982868217188c97d85e882130f1c9338d6081c72f140668c22810b3ebc2b88f94809f002408880e305420214225810d025a0ad4084804f005a00242988539097e16ca071c085025a030c0718f171e3e3c7431d8109021a042c15082bf04f6043c088832f055609e43ea8c2d2b7a313a071c1d704520424086812d02160a8404282bf089616d4519827b021e04440718d551d0239fc73d8e790c760e141978e7304f2398c6168c4f0ae6510c9368417110222143f28877111e19a433285e50e8a231a0ebc55b0aaa3f0a071c2a1010a112c29c81ef0492075c0718057059a3d3a071c0e30491075e150812d023a075c197905f1e8d075e01c811d0c76132413a8109021a042c15082bf089614e413d810f03fa03d40448111065e09e47a181d716fa30b41dd8c350582) (ReplayFast.packedGroup 6 0x2f1c0c4815318ce044457f8c25019a4b94069415382f631ac0078bc7031230943a289bb041e054c2f084190866088c6288245135a043c8568185185e030c0f388c5187625ec6314189869a057e622800f02be05ee0c4817b06da319c0078bc7041e0814273819723863144219851f039621d2102c18902f60db4633800f178e083c40181cb902246e419f8c44831305ec1b68c67001e2f1c1078c3b0346062462c84f7039630948d68aff01122dfc0ab87f28397003c5e3818918b213dc0bd8c6703962bfc85d887510220d548a68c448397062462c8c3b001e2f1c044835516fe3b4c6224189987605ec63389bd0a120624622914d101e20141ce81cb040a093c62842058a1228a20e5c00f178e318c0cb811b23e6030c1e98408831330ec1ad8c2502f6319c0078bc7137a1d6404284190866088c6288245135a277c61790ad18c6030c958417f887202120bdc35b02222bfc0078bc7184a03349238c51250a1e34406914d06a23112007c17f0312319c0888aff039610d4628834f188a086c1bb817b101e003c4388c6309d600ba0e5c34f28e631120c4c22b08320212069cc510ebe034a0bfc35d18d505ee89c8c5882bf26ec87a415da7ca4a1c4914153841e13e42f081cb0e364792098c1310269051e75a8e4d1d7a3acc76082810aa24f5c8138390809b02cc02640d38c4609e481b40bd8b9a174413a403f8b42051a01ec03d008600fc74b403d9d3e00f476540b98672034a045c0b9017a081200ac01f002a219c045947906d504563f387a1049204520a2d0a922ca10ba07bc6ed02ae01a2042cedf02ba3ecc78b83bb1cf600dc07b8265028a10f46f8855f0e5e1eec3de87650ece0f247d783bd1f2a02140a9846e82bb3b7c78b80f704ca3e2451e87c3103a0ea20a9d4b526e6434c9eb865d0cb61ac4997860f051d03de05183c91f12017c76f847d1f65028e05183bb1cf63ebc78b942b0f860ef41d540a380be3b7c7d78f170aaa08a41dd899b1cf63e5402c8383006e051421e8df1285605ec23787bb0f861ef4108815303121d943bd87670ec605fc07b80ab01461ed2042c3bb1cf63ebc78b942b0f7a1d9c3e1877b0f761d942aa80390452266c0a2843d1be23e54042817b0706357486993d710ee05fc35786b10c2616e42df927880bf3b7c1dd805f0d923c5c1e48f89245e425c7d9815f077639ec7d880531ef5017e1dd8e7b02ba062c0c48145087a37c47d78f1705b60edc3ca8f95010a50ac0bd841d0f761d949b990d3265e03f442c885d0f1a1ecc02f8128876f0eec1de87aa82bb0eec73d803705b61e540ae81431ef50b6e40d87c1077639ec78b82db28560f7216dc24b1f11057e16d9120828b3eac1dd8e7b1f66197c78b80390abe3b7c0a28475076e1eec3e187c110921e5c40e8897089a057caea84f31f5a4ddc7c483ff07e610041de83c91f623e843d38085124d0ede76f8f171f660eec397899b07920eda1eec3c91f5d0eee1e582cd0ef10ede7d98fab079e39ec7c48f170cbe11cc2c4922f1a3e099c1728f7a87573ebc40e8f89275239ea1d4d04d1f650e262c083e086ff18ec049437d846a243c1be42af855e20921bec2071619011e02389a4808b01140218e5c86f31d343a38d4286af4da439742f385523c52178c6c706f90b2e6749414858709948548e60851f216c43f4237854a1a92005c2a90015056e01983ff073a100c0ad8633046e092475d8fbd1e363d2c2aa803f051d08de1248910846b08d411b429fa5f60a7a158c3c70366126a157c5b91062223c1ee84eb0bc904261368108850f0e4420a88df104909e60ad865484df19540ad865282db105c16c825a8017048c2ad82f320ea1f0c005816c83d31c6c162418d81020824405880f0f3e1e3c0f4965103190986a0c905c84bb51cc649424d86fe1f4a093cb15024e2c120e6cfc7054a3dba0e3c7c10a561db20e2c2f109f256320d5c0b325bd064e1f484488323044400289d882df4aec9d1416982d2286c7884169808e010c76c41638b5e09e20a0c2cb077501be0378260826f103c86c8ebe824f2b24093813710da05041a88b16828327ac09fc34f004d04de093869102d21d2c3cf87f1115e4c6417a894f061e2bb2093c69102d21d2c10a8b09024e43d409b879f0fe222bc143819125120bd424093e1129e015c01b866108f6154434294af115104de584880b2299049e093813f1621049e10a8691263a2c34093869102d20d9c3a582150d9651ac8a694932b0237a49ae880b100e1e7c43d81910c720ac2093d4c7004e14040d984e1089e10f4587932f1ad62172086d1b3005a0972070c3a7242d02a610b948880cb02a4662831300c902a60128b1f01c22e4c108837510121f5c405879f100e0d8c5008a050ea604dc66a816b1b360434a4990f528e600dc63880790242048c09387730bae07140a082af0152365a09bc4a700c9049e0328025163e10e421a8cd9049a333a086c02501c22e4c58f81a900ca05acaf2895b185216b466c4101a1520922070c4b300cb009458f821901c2331403283111725019698f80e1198a009458f806510da1e7c0808081061e30a2032ccdb00ca0384662874b004a2c7ca9888d1199e188c1d8842907ce335c4a984eb17ca0d5c66e410180ca0384662875f004a2c7c0868101086a30a48fd8cce821b336c0128b1f0e96)) (q (ReplayFast.packedGroup 6 0x4fe256813f02c312bc5be415f89460ed462e413f801e044c57e84a318ba0ed41a88c42826b0ce461c41138226310c1a680870226310c1118089003a0144098411382262f1409a94c718d104d68a690f5100e1f6c0898bc509da318409a80e918ae0d6c0038087048e01441ce8c4f080e0d1486c8c392b6625dc616413586e6139c782411381d225cc62b40e982ee0d7489c8c6881cf0d74634409b81ce104203ac5af2152042a036cf55108500ce028803280bf18ec042405180be0d44028405f80a201b40288427000e1c1c4d6805f0402057a02fc05100be26b4016809b12ea0be46bb8f2c80bf0d74028c9ad005a03a44d6813512fe04444d6802d00ea026c02f839d07a2128c256853700a202241fe80dd0a9a044c335929712120c8a089c97f022226b41ce809b07a2128c297909480bf26b404d811307d6264c4bf809b135a0ecc20183d107fa030c01683eb00be044c08e8161027e0af485488f682c3044429b838d0a5e02242eb94992a2e141c100823b001e087c62b8bc118b62dec62a87490412231209fc97f02220e3404d89ad0ace0f44b04800280bf26b4a82897f0222026c4d68537027e0f44089802d00a22954111909b0586548494b951f00be0dbc411413f8222159c20183f507fe04fa089c97f022214dc04d89ad09ce0afc08983d10ace100c1fa813fa3b20b52089c2bf12fe26b4016809b00a2244452a909b0201026e4d68111005a026c08889ad005a1c2c383848f0d82109a04dc32901d6026c1ff83f513b5037e57084ed16a1021e0438b8b02c232b410a81130d1e04fc65a80df263a329a06fc173192604fc65a8161195a044c3478087171605ac18782fd184631fc0d78027122a13e443693fb0f3e1fc406f9692835f05cc102413f827e329c0df817382261d2c0438b8b042a0584656914d10160e7445780b50b1257a209fc1130d5a021c0b084690969044e6598313192643d409f835d196a13d4089413f804e3d2427b8113895a329a043c4af194e02245898219010e32d4a658875102220d40d78c92810f022409f87e712be0d740138087195e140c1f391d3256a045c0dd83a100660cea043c4af194e022409f87e7162610d410c8113034a0584656843f09ee274c3479021051a21b443483a710ae1f6c42f92fb0926131c0438c7303ca23240f4413f84ba04fc0b98cb506a209720b9d25910ea20449f28173192506be1a78173004d05860b084a9171505860b08215094e32cc0d781df0fce128c65381fd11a221d4408914d040b0d3c64941fd89ea13a465a9241195d077e0d78b13094e32cc10a947d10de1e340ef8c2301024af498741dfa8d60c3c64941af8456058601381af196a0584a638c9282c306bc65a80270e8a058465384a519662454436879f0fe222bc17e830f18fe308c9928691129e5a4a0b0c027035e32d427c82091e0e055c435909d222a05820d7c027035e06fc88d84a5194d06be6598027035e274c43a8811229a06fe1a88c92835f128c653417393ca27842f781618672321a089c4b31965037e13582f4814700cc018c1a9000a159c1fa8117035e10b4215812d0892044c1ce83a107fe100c0189243010a028c0df8543079209241e5831502c2280a051c3f5096a0c2c1e483cb062e280c051854301be0586131847b091103d61a6843906b603d207fc4fd2c4903d60d486c501ea0f4c57a8ad5041a18cc3c883e715f62bd456a8b0123ae077c43240f595ea06a43628ad5073a21cc20380c30a1213f45808b9b15f5038627380e101ea13f42818161018603fc1af8aec81ff05840618c27004e083c21c86e518460f9c0bd81af2d6a188c1d383b1183e00bc436887510ae204490b93e5182a30643af83b901fe444c1df868082c3309c013820f005e21ac43a909d1022467c9f28c170672306207ac4e701ea422c60c40f581c2140c07a41298eea4a8c16240f581c203d427e8c1c81eb009c613925910d64274436885702e62bb41078991132a04a45b980f50672305c36892131be64b240078475061a12ac60a8161183d03d610784e701e904a60138c2724b221ac84e820f09ce04a20b9c0e1004e083c273811d022209a46118a4110d6427427e8c1d0253055c07ad11501e90386273941306a23084013820f09ce309c28780e123ae217c3fa40e1804e309c0708129087210dc611412987a603843a2820f09ce1474437878d02e604a497280fb183610b4609417387a6030c273820f0e8a147443a881127ca306443985d7025603d619c8c1681c3128c60f820f09ce2bb40708c15005e21d440893e503fa3062070c1730d320d9c367820f0222308c715802f06e20e5460d886d0c1203d442b80e1085d07f60888c23023a09a41538c1306d218440fe8307001d07f610a83710d1e128c60f41f589f217bc066919e83db3a54760847d1d61079e1c082c8839b073479041b588ee14ac0094189836a0622085c5af021500ee01d8450801307d400441bf837e1e820f1c75106f106160fe81848047008401141cb8a660ada025ce85009500a60b48444802f00a400b419785ca51320c4c43108f106160f6827c8007087c245800282f70f9c3d040ef87ce46a449f8627120e14fc1d286e7080e1024077852e82bf0224016832282a71f2c39691dc801f003c0af40d387ae49640f18a6510d5003e0bd8c6b001e) (q (ReplayFast.packedGroup 6 0x7fc69784e7002e58a4699401789d6005a033c06706ba300c08a84ed016d04561a88d0f28220d448a68d0e80cf0d44033410590e23d4a060c0c1069e300a060c31f0182139c27c84ed1a7602de05b8d328183021c18f8d39018203260288b53019a530c67d81ff0416367424881e1033e34cc37584a907ce34bc272868f22f62342060d09d10d601445a9820b063e234469c4017a156005c69d40b780a207fc69c80b709520f9c95388571a5e565c9bd40b78a0634e43a5886d00a22d4ca988d2301474ad4007833a80a3014405b968906b6028c05bca2f016d028e0448bab1a1e084c60180a3097a34ea051cd0f010e02dc01286df0a064ae48a688070fb602e469195b3014633ea05cc007048d02de6878d330456569c60140a3804a0af403381fb12f5019e1418d0e80a3088c02889ad026225fc65340338262021a018c033180600c401ec35d1a7500c65a9821701024534407878f006200f406190f509ce13ac00782ef1a6500ce5a9803d06e64534407887113d600ca01ec0810ea6278c0f295e480672d4c0408d0f030e099469d8363153a2a8406680c9018a329c302914d010a047c0c6816502ce1d8c4458523003a3a02018cb531a4607fc87b401786ba300a007c0170222001401e80b900660ffc201800f0c460e84018400f801e0c5401e80b90066100c033801706ba0ccc1ff80a3073a003c2d7894929c207040888633061e0d0c1e5837d016e0a2205cc3f50065028e18b800e80cf019c19980170be20a641a1803c80cf00cc199803d06ba070400780170b5e044431983f500ce028c18a830f1292021420183ff23ba0eb41ce903504e202de72383bd028e1ea41318a0308f61f640ee930304fe05c409184411ce5028e1fa82e7230d019e00b85a5001d00f600b85ff001e0c3c0198017001e00f41e58162807b003c17f8017022200f40428033073a0e841ff800f04e216bc4a483f50806159c002806704aa094c44682bf077a280a033d39b07c60afc95c81fb14a900f62fd8017806601440d48567001e175c18a8317061e0bfc01e852f071a181c3b0839d071e1aac00b808507aa0604034812f16c2285c381403d80a2003c18a803308060d741e483cb077a028c042839d0dda01a40ff815704c5005e1d880a2801f003c042401195aa13e4580400f80660f24007834f001e00cc20183ff007a17ec1d683f5016e01440d4894923ba17c41ce80670c66005c05c92ed03620c0c47183bd094e004424a40b980a206a408280c0802f003c019840307fe00f42fd83ad0be20fd405b8051035202e408280168173003c05b805103524bb408a821d0172045a08ac0b700a206a49768033073a00f42fd800f08060ffc1d6800507420fd408a894923ba410c0338515022e12a41bd82f70a69045e019839d007a17ec007840307fe0fd405b8051035225248ee9671208618cc00e832306fa0bec85480118022051a08ac6230061019e01e800f016e01440d48033000a0e741d083f508060ffc2fd85f1129209248ee90a900ce264c1408235002204161a1829880cf007403383d8807b003c05b8051035200cc2b3800507ea0d742979517073a0e8420183ff00621e441ea824923da264a018c117073d003e01983ff07ea0e740288403016e00c42fd810512223c6c7de8fa3007a155409f90a9022a3e642218415001e1e846248af711da314a09fc0510bf6056a08ac633215220fc7cc8e7d121e4372082c0310bf602dc02881a900660ffc1fa839d080609248548105107e56644c98281003e089caaf8010820b02dc02881a9049200cc01885fb07fe0fd41ce924f06c2470415f899311ae4d8a018c0b700a206a401983ff073a00c43c886ed03fe09241498389089614bc0c087b909f6264a018c05100660ef401840b7820a02dc02881a9006600144a4912f08060e841ff8115231242040fb81ef00d628d44b34115820a26bc897803300a2100c1fa842d07fe0e743128443129202dc42a84e3022a0afc1de83e2822b44bc0e081db03de087481a824d05d2045429a83bd14061ea423d8262822b391c14089930ce60a6c0ee81231ca611ec220410580a200cc1fa842d0f220b34028803307ea10b41ce81ff0f220ffc4c9810506ba13dc3764105885a0f5205bc051035200cc2b3966908060fd421681150f220e741ff824903fe0f2c1de828113260044a0480b727120d7427b810480231f740e980111e2a3c4c1438f0880231f74019808505460fd47b1801107923daa008c2a304da00441de8f60826b090c02041138c6e1bc446340e9813a096c035814481cf282caa040e3827e039c5be813518ae038c1a683590682310c5e28c3903460572071c13f02262bf4074834f06722f14071882d187104fe0898afd01ce2df4108813518ae31a41ae8bc502ae04fc621834506b630e407181a30cf2072209fc35118d1039e09f8bc501ce05dc074c0e9188505de09a8c57027e2f140898afd067a30e43688a2b0966003a074c13501d2315a0afc1bd000104fe0af8c39026a315c0898afd137226d40b08c6906a204fa0b0c20b13d6427c0fa415f867204d462b813f89ee3c1209ac13f18d2057c4f5886b213a05840898afd043226e44da81f5026905860af813f18d2531c621415f82c205dc62184ad001e044c0af8afc82ef0d3c5e24173873a03fa069c4f901a5) (ReplayFast.packedGroup 6 0x17040a44003935a0ecc019808900ae0c8c00392972a4203ac1b080dd05d2013c007811101260f24b1d84070006006ca1483f1066e1cb449690a92c19000e00780890066015c1d9804f06460ba4075800701260f24203951f022258ecb1b89ad252e1d8406e82bd05b2036c001802512ce0f0c1f881252ae2114c2ea4007876603ac044803300ae0c8c0278345000e1bbc174800f135a044403882f9084a024c1e4963b03d605a4a8f8dbf012a02340299024811b003c78f81431f21014e04680311e223c840298f0e811b3da47ae808d1edd00c6152803103e5025676b8ec51dce0a944d04093801e26b4ad4867313260a6c14a808d8cc22634a1f4071935a092415c80970792198442180a500e1015e1d980eb0d920ecc02783030d5a00cc00789ad049256a406b867305364044117866103ca0fdc20089930df219fc44b805706c2470425682be80af0c0c80881e508020374118800f01ae26b40038755019e03540b6810d004215ac2438387012a14b2019c313076603ac4d682232136015c94b8471009e00cc148840107f6003c09881112c7650a41e183de80af0ecc01989ad2136088c02789ad134e264c1248401083d00ce4d6822300ae47e44d682230766003c08880eb00660ecc07589ad0446003c0468131004d02360428433135a088c00784f90262328202bc9ad0446003c08883550066088c4d691f907660214072843306aa088c00789ad252e04e409889d5004e015c4f684ed1936114c35f4057810a044479c84f7004d013e1d980eb03c2021408880e30766015c39a81bf009e0e74200882302ae13dc771404f810a044407180570e6a06fc027800f135a0224003808d06460ba40148d831cb63c7c7628f211e1e055c029408d801e1d5419d8201001e1c240584057876603ac06e800f135a043c04680e107f6100414287a12ba6289402e8e8500ad023604683b3009e02e400381772a3e31545e084ed005502364d69521009e0ecc075811101c6003c042808908d2142400387e12c1a3d641a283f721b206c440982fb063a1ab4364818d0119013e0448b690766013c08880e3018602145e48c47128210cc08d914d18a63194407809310e2074a027c3b301d6052c377804f122204fc273811101c6021433e80ef09f21cd2077c00f022203bc1d180fe8297088c4bf814a8127003c0b9404f8766003c04289ad0222024c059804f0446426c4bf8a332abe1f840e4404f876603ac027811101c61784a09404f8222038c04283b30186024c0448b69086602cc3a1800f21ea2ef460c8c3d118a013c14283e71881024e1d980eb01260786111814b8222038c0428433001e26b4a90929702620dbc60d409387661bbc08880e3010a03ac21980c3012629540f040938766044407180eb001e0224087814b21ea2ddc5de8c192a22055c2f0809283cb26b41e841e1989a2efc6298b9b1879077e6df85cd0e0904fe09f834918c9074e488851a839304c476441bf8222038c042808908662de20cbd22f04962064447881b112e004c37c852b0cc2196c32e88ff0a4a37742c98749280218dc04241438496207c3cc922f04ca003c7e38f81028650cc0c3801d1d02568c1338196837b0e7400b41bb8c761efc3de888f0ece11520d2c061096901fe1ad807e8233069467c407f8eae0d7403f85030a1206ec08c85a70222220c002800f0952118438941bb82b601fc088835d0a06220c9f185090b5e169c2d583c3063a061625a8757022200146748183080a0e2c50989b2823354bc03fc00f0222001403f906e81e71d3408c85e7101622bc98b8b2f086a33c2058c4070b2a1042057d47908d2547c2bc81d9030a03cc05781e7016104767e18fc50df23ef202bc11d00ae0c240a793cc8363125cb4f41af87e63c6a0d4cf1d1e023c7c788819f8c7659d20c6c37f2b8505de1fb87e082eb0abc1c841719a1210d45a241678eae0cea0b2c3c902b5058e23e805282bb0f3c0adc00f0ca1054e624843515f1022e04583f0828f05940b3876e828b1c8c24c8466827f12dc1a484ed1791047e2ad82408233179c40588af0901045e05092a1272104560078ebe820b575c12040c9878604b2060c6df2c3902de139800f05fa251486d4067916e0c8a028d5d91d89011610b820d15cd00f60228ec6806341b41204017818234e40338d3b007a005c5d580b72d11005e028801701c600c408c40b7822a0a8405b4067818203241a88d0f00ce51ca064c01701c601445d5803106a2343a060c11900a2005c071803109662eaa00bc317007a300c0288b53153a2a8400b84f902c243d467d83391a1d02de01e8c03010e01445a984f901a603040648d0f213a202441a4017862a34ec1a880171a1d00f6042803d016e343c08f8bab022e1414082411f816e014468781ff217e43d440584e709d6215c699962907ce4a9c697815302d64c0208cc0b71a1d045e08b834f1a1d045e3a9805116a60d7408f8117023234cc691950101fa030c8da411f86ba34ec02881ff023e041669984eb00a22d4c082880f1069047e1f392a7001e0b0208cc35d0ea601445a98969022e34cca8080c302ea0b5c907811900c9045e69d805116a6086499c8875102242fa08ac34d194d02de1a88d3b069e300c0288b53153a2a840b0833919f5005e5d5805116a6085c69c8dd5101e21c4a3e83b521ea)))) (q (q (ReplayFast.packedGroup 6 0xd6c25384ad001e00ac0488087047202bc2738439017502461ae83510966129c256800f012202dc05784e7017643d406d40bb80e6003c3aa874f21ea146c04b8063067621ac0ab8007213a56ba05bc00f0eaa037487a833b01bd024625680910872005a048c35106ba129c256800f015e139c05b8439012102de066800f095a129c057870906a212cc1ae81e906b61d5418b86c9003a080405b833b08c20dec11a82b5022902de38487550af20ef412c82631d8211d475c40af8eaa1c444a382f680db01b4003409f8e66051204ec18701cd0266007877080ef003c340406f8aae027a035c55b209e071c8e8400986320024042801f062a0c042c4821d030e067425484af079201ac11083c9007a021400f85a10c66003c0e08153044a09240ec81d101e602644ce83ef00de06d47fe406b9d0a0d7400781c106860d6405d90050d9a1ec423e834680130c541ae800f0382061c3b0819500d600240ce84a9095e0f240428e8500ee547c2bc93bd03e101de10f8077108501ae18a8195060212a425783c9010a02740ff951f00d615e2004c3150602087400483c7056207dc31440a788725b14169409b89da46b2048d0f517e901d64c281c480db10fc02b406b8a0a117a033c4392d8d015621c80dc809704941ae81388057003c083402386d203ec3d9401fa48e056c0ae802b00420c440c3800f0c46008c25783c9078603240cd91532d6a4bec08581f728ca259c0e086230826003c4ce801f01da08ec09e804a803f0214007863303b60364273801f03da0a5a025c1eb07f6547c025806d012900ae0ad8055001e4804010862300460d6c1fc802a80ab169c01f83c3032500ae311802302ba0594343823b00c2003c1508359206e029c22e82bf0a1e0a444cc4021801e00040ad401f8246108c423843a80031b242d7802b0646019c1e480610b4e168404d80b7034a245c02a818300ea478ca32820d003e008403580910002133416b840a812308c44c58227012101561e18689016e026c36485af0056019c1e480610b420f3c2c481a5122e0c8c12b818328ca083402a81e90002057c1b04055807a0214319834311ca02ec0578091016601540a040af838202640f5893d1d7e0734512813d08b6076405781b501963b8a05dc1b7048605e4125867b2a5a081a000c1e928ca08341b0850f02fa0afc00083310e7102de36485af00560c8c03383c900c20f0c1e7808506b20d6c34380b70d120b440d28459057e143ca8f90f5044902de1a083590056019c1e480610b421b242d7891703d202ec241814d03f1026e36485af00560f2403085a70b4218940c8809b016e0d0448b81a503d2072c24140b781361894311861f0d9216bc015832300ce0f242d080b7068a061412f9527123a02420c2c01f044e08b205bc5a703221c9436485af06460f2403083c306c236f419d820b122e239c22b81848137169c0c886c90b5e00ac1918067079201842d083cf11ca069448b88e711a6060c16b809a80570f2403085a7079e1b241a8875f016e0d3c1378191034a072c15f850f2a3e0a4401540678b4e07ec36485af00ce0f2403083c3059504de1508136807b011caeb803c806305a478880311ebd09367c585792749049e850884308fa0ae2001c003024d03ce00180f2815f000c0574171800605c2125c0030a2506de00181b681ef000c07b41538006054a022c0030089039e00182ce800b001407340118006004206fc00301bd03d600180f4807f001401f4193800a064a026c003009905e60018178838b000c0e241ab800606aa124c0032605091e001849c8467001411941ad800606b2122c003142d01ce0018072840f000c10341038006040a121c00312f904be001812e8473000c11c423b800a2562034c00300d108d600188828463001445e422f80062302115c0030df9089e00193e2844b000c13f418180060602111c00309a5087e00184888423000c37641ff800607fa106c005058d082e00188aa8413000c32b4205800623ba0eec00303b90156001805483fb000c3f341fb800a27ca0fac00316b507ce00192de83df000c5b041e9800608920f3c00316310796001891283c3000c57641d380062bba0e4c00315e906fe0018b0c8363000c58b418d80062b220bbc003161105b60018b148297000c583414980062cca0a1c003166d04fe0018b208273000c56c413180062c0a092c003164d046e0018b1a8223000c59a410f80062c2a086c003163904060018b3881df000c56940eb80062be2072c00316ad03860018b2c81bb000c59d40db80062d0206ac00316b1033e0018b248173000c58740b180062c02056c003166102960018b2a812f000c56e409380062b9a044c003158d01c60018b2280c7000c565405780062cf2029c0031685013e0018ae28067000c575402d80062d72012c0031689006e0018b5e800f000c59f4005800a000e11589ad005a0224019805706460ecc4d6811101d6001c3b09521252e000c16c80db12ce049403182fa80070ecc0018401009e006c08081e480370ecc019808900ae0c8c00380eb000610040b4800f03d60fec4d692972a420d8419282e9010a0444b1d942914aa0cdc287892d08d242a404a8485003600945128f851ebe4f447c340258732205440f813b0f8a0b8478794e52061006e7d38f6d1f723e047c88f9d015a) (ReplayFast.packedGroup 6 0x207c3b2877d0542003c00480170bc200840b48187079e0f0c04295d30e7a05749dc8413230e09949ff818100ba0d74113841e80f70674006406b802e17841f6403381261784019406982fa051a030c6cd08fa1ec2023cb710bc2040a01dcf0f05523aba015c02b00730f24006402b801200741e683c105ba09949918085005600e406c82bd008e0aa4789803b1e01011e7598ea5007752b46b6403985e63ad2015c08500560aa47598ea5018e35b2015c0851d3a3c4c03d8f0080270d14009802b001e0a8401088a11d7d004e015800f0076003c150802b068a4a3c015800f05420d7401c8235008e00240b495c10e72073400986590cbe118c030404780560a841ae80392a3e08d40078009091a01a40b495c10e7207341cd8013102a14a432c865f0eca01840238465018207ca034c02b001e00240b495c10e720734009865f092e018678c82a51ecd011eae983af0e7900ee1a2813680430f2401040398542003c1a2839d00724364753403985420d7401c8227046a003c0158005073a11a400481cd2b820254ae9816329ca3c3a01cc00f066900ae015840105420d742848235010a003c004803902ba03dc76282a50e1a0d1476b8579013e077a01cc02b0186140c284808509ce003c004835d0072059c00b863d06a20d1402a95bb0232356a01cc02b0802003c01c80090dde0a841a2922702de00c423e81cc807300241508ec5054a0d140b78ed68057142404284e7001e0a8475f802b00d20d140b7402b801e3afc042835d05420d441a2816f02ba059409784dd0056051a01bc087087204c2006c00d010a003c00480371e22396c78e863b0076011c85c88170ece367c7948039072e1eb429087410a5215bc2b68f210de219ec46387f71d8a48a4787403980720034042800f001200dc7888e5b1e3a18ec01d8f01008e42e440a813b04ca0f94174829b2bfa3c6424b832d0a9a104c0ac81231d3a0fec78d81b51e41003601b800f001200f4030800d2172360c40a826d07ca04ec7298e7305d250fc741400d801e002401b8061010a18ec7948e751bc63b644d1942b0f761f043de8849112e1d9c0dd85211ac61d04294856f0ada3e4c46686f10cf600347c6887d002e062c24280b50499018601b8e7f1f1e3b9400780091efe058c7e2403987a200de04283bd001e002401080371cfe39342bf8e771d06098401c4037801e0e741de80d70042021401b8e9d1d7a3acc14080610fa100de0048085024600dc7628f1d1e423c4c0308a3f002e3c5423d81ae806f02140048109006d00e603583f31cf100de01b811d26fa00e2035ce531cfa396c0358e4c83233a0c729904d1ce901d609180848003000403a40f7800203da022c0010089005e000801681c7000407140878002021a0c2c00103c5060e00082f0830300040d6417d80020912097c001025d01a6000806882f300044c0417580020a720b8c0010301059e000822282cb0004108415f800206520aec00103fd056e00081fc82a70004b1d414f800225020a6c00103e9051e00081ee828b000487e414180022fb209ec00119fd04ce0008cc8825300045ca41178002334208ac00119bd036e00080da81270004049410b80022fd2083c0011a35040e0008b6e81f3000468b40f380023392038c00100e103b60008cc081cf00045f340df80022ec2066c0011429032e0008a10818b00045d040bb8002345205bc001182102a60008bb68143000468e409980023502048c00119cd02360008c0a81170004670407f88da4f242dc8f86809b135c789403987e63e9201bcf1d00423af47e2800f00123b9401b806b00fd00de4318fa4804310041fb800f001208fc1e58021006e3c747e28fa51f7a39fc01c8ee5272e11ec15095c3009a07040998f7e806f00042008085001e002431d80371d0639f4729847b037900de0008085001e002431d802108020fdc11f83bd073a005c01b808d01163e6423d8eda811b3e8c23d8edc811718ec2dc83910e4e179201bcfa90ce6080c7cf4021800210041fb8085001e002411f811d0c7600dc1de839d0042005c2b8808b1fa63ea40ba8fc081171be433d841d1e3501fe1f98fbc80c3003c01fc63b001100de74186f91cf900867cf86f91f31007e09693e880130024773814f011900260048f1f079256a40eb8fc31dce3a0401b889f0f761f0c3de80850eca1dec3b38d53077a3e72004c19d0796007478f82651b063e42000c15b0792007c01f8099065e10dc0048001001e25e200fc02100c2002405b8311086e16ac2c48085003e0242010c541016e007c000800f079206640cd808b08150026010815b06220022030c00f02cd0006030800f02b60c44000406182b616ac00f80850b1201fc0b2806101420084048c4a9015206e405d831b09ea43d404840bb82e2446c08140a98492091c112820501521a3ca638d30816f003c00040a182b6003c00480008123341c029407d84ca26da035c6f908f601aa03cc61101f60da410c94bd00ce376c2509641014e21a443a807900fa1f6c86187750b76028405b828b01220caa05bd0ed0ee635fc0a387c8812303ec0d181a10251008e27c90bb10d6229c84e88690ff221d421c874506ca4d4499e81a3233e1b4483e80c50dfe19843b5802301221dca057c097086a10e45f7801f17e9024607c8116805702141a884b306ba)) (q (ReplayFast.packedGroup 6 0xc6c4ad911b00950076032839d000e00343a8800f000a00bc801880f10e2007430b8085087200dc0e1810d027205cc855813e803b001c4ad80ce801b001c0388217007603cc8a6880f10e2003400e84af00c90076a6589d301220d74073400d805e01c400380f3229a203c4388217000a0074094808111a2003427383c92a3e17b201dc0070ea601c410b802f0966129c09481150102265a017c02f18620d6c020402f8076001c0e980e3087251ac5ba80410f262eec0178c2b211500ee020835506a600ec6184041800a304a01dc1d301c610e45dd8793000e034c1a68c12806b0aec1a0829e804b1b44a004017802a0032003c005000e021400b843906b6021a00bc35b02ed001e042814f006a06e400b808f0a3621a442f803b015e010421c8025000e52c4253806d095a0152020c035015e053c0dc8017011e146c434885f0076028407c94b1094e12b40a24035800a021401a843900a500d61ac8176805f141401740178076001401a8057002e010c0bb80970a0a03c40208eba802f005c0268025010201445d14057806a013402b80a1004a018405380fd2392342202bc057008700ec00b804d0102021421c804280af13e4107803513d621ac84e919f029200141a08176806b005c01d800f000a030c01a800900be070402b80db010a12b40978433007e01dc1f3903d07923e92030c14f0142009466695cd087223e202fc00f0186015c04b8505010a0bbc097405780ea005a028c4b30075005e00b805100ae017c0a7940f000a47241ac8c8a80bf053ca0791c917dd015e028801700ae042c02f8be280af00ec0288061001e00142598057010e27444e68b8718de10e403c40618142333402fc0fb00cd015e0a7940f095a00540788505081a39f41f384f51a01014600b803b000a05dc0128097036603c428291cd003a39f4020c4ad09ea037200bc017004a27ac437889d000a05dc06d820f029e00ec0268051239204bc080860f240a0ab402084ad01b9010606d858d004a177415e81e500820d040a44041a0fa22ec02082aa80a321bc44e88690fb6036c026811b00a204bc0809091026a4612028c86d0f3e036c107803b001e05cc253808500aa015c02883190065005e107803b001e0214097843902e6028400b84a7299602ec436879f00a2010e18c80c4808319dc828403b810a00ec02f810b020e1d2c06d8219000a021c097800f009a01040628081227e005c251817306b602ec0ba80d080830104257801680830014043804101f212a403080ba8083036c10c804d02f6010c0508041063501861ed835b0141017e01d805d800a014e1ac80868077013421c80530b2600140bb812f007601cc019805d00aa0d641ad822f27f61a3c251805680bb0c6c0128043000e13a49fd88d10e321a3c348886906ba015c052885f012e0ec4674843d10c100ee026843900a6164c002817706020294348818708721d3c1ac809700764fdc4e9405182d6055c0c7402383461d0c21c84f900450136071817f0391011e00281bf02ee446c013403b806612bc06e403380660d341ad80ef00760224a6380628087140c051403b800a0d640c64033800a0632011c02302a224ca017c0f12a01008e85d886b213a08640118155222900ae2c5860d27b9007e1d3853c8037001401f8086803300140434015833a0074042800504e20b3400783c507960f3c004804d00fa35b444487c502d23ca4002823d0351004e37c804306ae14ac2364005801e017400c82a1005600142348009002600540ec8235003601444ee80b308fe06ac72990a10af2569404f818305bd006e150802b002a07640428019000a007c00d8a24803f0a84015801503b2021400c800508fa073400dc1ab001a032407b4015aa3e001601582a100ba05a400c801f002a00741c982dd04ca0f14042805f0076006c23f812d0356101c00286dd27d1007e02e800900be006c00f8fc11f1a39f477181631ef9007e01582a100ba017c00d800d0786101c0b48009005e08d4019801f0fc607340e78a248067021400c801301fe05c427c8164805f00ac02e805f0036003400c801303060f0c2038085001207040e881d5005e03fc0d3908f232e05c411985e10df2038c0c482b8805f05a400482a1003e01440e68a250d3e065c787401b8056021406180090032004c27383fb03b213f401780470066006c05440338bc212e406f402f8066178404e90f5005e21a43fc8061015e0234035842d02c901ae07391f706720502030c02f10d642743a290f5264e467c07c8339027900ce87a801b0142026405b831302f24c9a00dc63d087200cc993801a80bf021400480190026005c2f0863b0c6e4f3c072405d804200aa024c0bd02a500ee00495c3144a067c02e402b803200ac3d88ebf04f60024024801d04ca401401d86cd0d6a3a746cf806e80931b342bf80090076006401587b102c6401200cc4af00320124007900500c20f2403d4049802e003c00480490032017c9914049802e003c00485df00324014366818700760f240b4806a80330064257804902ba0212024c0930542032400683c50259006623480930042547c2bc82090092006425484b308c60c540af404981260824024800c812712bc00780932b8600240288021144a073423e805f002d024e00781cd095e003c00480510042289423e904d102a) (q (ReplayFast.packedGroup 6 0x12bc018400180160014007874f0066010c008802d000600d400082510b2600a400680088007001c002800f00220c1400140118626001a007c0050039002e00280408013008c00f8024800f006c003800b0792003c0108009135e0062003c015001e006c00280410026001c01f8011063200e42c9803c8023006c0028041001e00fc008803b010200da001c0170005010600b8086804f005c013403d802e0b8a01dc0170ac900e600b882a806f005c1154035802e0782018c017037d00be00b81b0805b005c0b6402b802e052a014c017021d009600b80b8803b021400b802a8037005c00780850036001c1e482770039005e00b83cf002e0f24199801d801200840058019803a00640b1801280030af4000400dabba0032011d2fb0019001e0038f1c8043001c788401d800e3b1200cc0071e1d004e0038e5a80173c84003c00f000e00242ad8005002a004c00c83c9020a1eec3e1813b103a064400e8015079200f40058005005e02147ba8ed91f2650fc17480e902b500660098005002a26ac0108005002a391c00380090026047c3e1881d0ef61eec09d8087003216241e4819104ce1b241e1802f010a3e147ba8eb11db23e4c31e812300b250fc0b690330105007600280151086049c71c4019800a005472380090026047c3e1881d006e007413681908027001c00580190021001e0058013069a001c1ad8359000a005450680251022008c1598021020a1f0c40e819104da007400a8a0d000a04143e1881d0f7604ec3e2803d00120d8c11486c90786061401780851f0a3b647af80311eea3e4c1c1943f046e16ec08986612a0d008e01b82bb0016004c0028a0d002a391c12087c3103a0644136801d00921b241e1840b005e021401a80bf0045007600284d480270d6c1ac834d003a002e01c801504ca00dc01e95cb0f86207470c8037005a002c1328015006e00f4ae587c3103a156c45f400b8016005c139803b04ca005401b803d2b961efc44787bb062a0c3c0428005002a00f42ad8f751f26378c01480131e820bac17681d907f6402c5b48f8700fe04841c285b920b61bc437a8d650c6e02ac8ac4013800a004a005c00b0082099400a8037007a572c3e1881d0ab659e2020c26506963a52005c015006e39d4020826500160212020c0371d6100ee01b8ed88073003c0044037802a00e2017d0b90011004e7c980131f1900b600a8e748047008c7c9402586ea4f2c0224001804a00b4017843900660ce400280070cce000487a402d8022164c00686110086414c01d8439006600442c9800d0c22010c003866721ea1ae4acd86f900590096021800d0c2200442c9802f087200cc01280070cce43d435c959b0df20104016c047006e00b2023c35d06b6011a01bc4e7006e05c2020c00721ea001421c800189460002012c02f087200cc00680111146164c01d82fd06a202b421c8433001a18441b48025008211a400284a30172050c06a835900b6013a020c74b0d1e1c7ca0086f327f500963a5800f094605cc0a681110d1e009201dc011087200cc02182fd001a228c21c859301c20c6c1a880ac806f58a40ee40018172003c0a6817306b20d6c000402f8086003430880110b26414a008c011005e0d3400281e0805f05fc0714011805e00dc01d80070426038c8db880f10e2256c00380e304261d4400280b100220784783851d01ea03aa01dc00501c6021421c835903c100de1a88007000a038c4ad835b03c100be071817f006500ae21c80868047003c2ce8068803b001c071895b002243d200cc00500320c540bf81e0801b0074020802300aa0d040064023803a0104028400d800a003200ec01d12b60014098802306b60492011c00502621bbc1a0800c803b006400e835b01210076a63805d01cd0036020803b001a333400e835917d100760488125242213dc276806519c60244092800f003a05cc669400d80560104025800d0266531c073400d808200dc006802f009a256c4fa89f917c6008c1908b90809b010408d94c70271012e1ac803a806f01340258037009b330c02980ed03ce0d341ac8cbb2bf22f8201bc00f0eaa0cec01b835d17c100de0f38037009a0d546364037997603b401b81e680a70014636405186b60152025c05102fe012a028c35b003100ae028804b005633344ad809080a30d341a8802b000a31d2026c0ed013632fa025c02b024a00141ad8130805700ac02580050261012e015834d0236531c1ac8138805700ac1a7804b1996256c079404b809a014c028812902660ed4a3590f5022a012c27384eb2c52022a028c04d00a201541ac802a80a310e4029802b28d60d640284055800a31ba029c00d062a00ba028c005170501361a7802b805605fc073402b809a00aca6381328057013402995f9199610e44fc84f9005642ec43487f910d6229c02883411975014e00280872bf231ba028c4f90e8a1b44155907d02564cf437f89890ce9013619c817f019603340b080ec809710e4025400d84ca0032025c435022d00360068041869a0102021c219042a00ca020c0050077021c0bf8130806f12b43108064803b45349088b99101e139c061883b064e29d2006c01d001a12b4032400d803a001c006914d101e21c401b911b027100de1ae84b3024a3c1c019400d82fe003200ec00d000e00bc00e803702fe033a01bc21b0b26) (ReplayFast.packedGroup 0 0x38005001e000418f802d06a20d3c0178339004e00ac10786d11be6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36093 : (runProg 6 (evenMask 217) (s36093,get4 s36093 0) p36093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h48 h88 h90 h92 h94 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u122 := (R u94 (R u92 (R u90 Z1327 90) 92) 94)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,Z7849,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),Z4341,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1968 102),Z5173,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2796 102),(R (R Z6392 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z158,Z3793,Z158,Z158⟩,⟨Z1031,Z4628,Z1031,Z1031⟩,⟨(R Z2158 u44 44),Z5350,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2988 u26 26),(R (R Z6804 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z315 15),Z3986,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z4783,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2381,Z5725,Z2381,Z2381⟩,⟨(R Z3201 u30 30),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),Z4168,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4936,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6064,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3373,(R (R (R Z7499 u24 24) u88 88) u89 89),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z789 79),Z4422,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2002 u47 47),Z5203,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2837 127),Z6548,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z4663,Z1076,Z1076⟩,⟨Z2241,Z5396,Z2241,Z2241⟩,⟨(R u127 Z3056 127),(R Z6914 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z360,Z4030,Z360,Z360⟩,⟨(R u92 Z1440 92),Z4808,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u49 Z2509 49),Z5818,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4206,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5009,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u100 Z2679 100),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3437,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z889 u26 26),Z4484,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2087,Z5263,Z2087,Z2087⟩,⟨Z2880,(R Z6672 u122 122),Z2880,Z2880⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨(R Z1150 u24 24),Z4728,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2312,Z5451,Z2312,Z2312⟩,⟨(R u92 Z3106 92),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u1 Z411 1),Z4072,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z4856,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2534 113),Z5867,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R u100 Z1848 100),Z5066,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2719 49),Z6264,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,(R (R (R Z7563 u24 24) u88 88) u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,Z4528,Z967,Z967⟩,⟨Z2131,Z5304,Z2131,Z2131⟩,⟨(R u49 Z2921 49),(R Z6760 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3926,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1256 u26 26),Z4761,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2344,Z5500,Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4125,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u94 Z1550 94),Z4901,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2551 49),Z5994,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R Z3316 u112 112),(R (R Z7402 u24 24) u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z731 15),Z4301,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),Z5090,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,(R (R (R Z6352 u24 24) u88 88) u89 89),Z2768,Z2768⟩,⟨Z3540,(R Z7765 u122 122),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z4346,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5180,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2806,(R (R (R Z6400 u24 24) u88 88) u122 122),Z2806,Z2806⟩⟩,⟨⟨(R Z167 u36 36),Z3800,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1046,Z4640,Z1046,Z1046⟩,⟨(R u108 Z2173 108),Z5361,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3018,(R Z6863 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),Z3998,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 Z1428 92),Z4788,(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨(R u102 Z2391 102),Z5731,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u94 Z3213 94),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z567,Z4180,Z567,Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4945,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z6074 u104 104),Z2647,Z2647⟩,⟨Z3380,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4440,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2024 u104 104),Z5215,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6600 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3848,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1095,Z4674,Z1095,Z1095⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5401,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3063 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4042,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1465,Z4826,Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z5831,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z7255 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4226,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1782,Z5037,Z1782,Z1782⟩,⟨(R u100 Z2689 100),(R Z6200 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3455,(R (R (R Z7545 u24 24) u88 88) u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z925,Z4492,Z925,Z925⟩,⟨Z2099,Z5285,Z2099,Z2099⟩,⟨Z2886,(R Z6714 u82 82),Z2886,Z2886⟩⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,⟨Z1155,Z4735,Z1155,Z1155⟩,⟨(R Z2318 u47 47),Z5461,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u108 (R u92 Z3117 92) 108),(R (R Z7047 u74 74) u82 82),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4080,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1535 94),Z4877,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2538 113),Z5954,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4266,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5072,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2733 113),Z6284,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,(R (R Z7612 u89 89) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z974,Z4536,Z974,Z974⟩,⟨Z2136,Z5311,Z2136,Z2136⟩,⟨(R u49 Z2930 49),Z6771,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3946,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1341,Z4766,Z1341,Z1341⟩,⟨(R u48 Z2349 48),Z5591,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3165 127),(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4130,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4910,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6004 u104 104),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3321,(R (R Z7407 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4308,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1900 102),Z5101,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2777 u38 38),(R (R Z6366 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3559,(R Z7776 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z763 15),Z4357,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5191,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z2815 63),(R Z6444 u89 89),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u100 Z180 100),Z3816,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1063,Z4648,Z1063,Z1063⟩,⟨(R (R Z2211 u44 44) u47 47),Z5368,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u63 Z3025 63),Z6879,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4006,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z4794,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5736,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3224 u122 122),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4189,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1712,Z4955,Z1712,Z1712⟩,⟨Z2658,(R Z6100 u122 122),Z2658,Z2658⟩,⟨Z3399,(R (R Z7529 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4450,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z5221,Z2029,Z2029⟩,⟨Z2855,(R Z6628 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4692,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u108 Z2284 108),Z5411,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3082,(R (R Z6949 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z400 u88 88),Z4050,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 Z1481 94),Z4837,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2526 113),Z5842,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R (R Z7282 u82 82) u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4234,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1796 100),Z5048,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2693 100),(R Z6228 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3462,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨Z941,Z4508,Z941,Z941⟩,⟨Z2115,Z5290,Z2115,Z2115⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z6731 u74 74) u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z270 u38 38),Z3885,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1174,Z4748,Z1174,Z1174⟩,⟨Z2328,Z5485,Z2328,Z2328⟩,⟨(R u63 Z3128 63),(R Z7058 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z460,Z4098,Z460,Z460⟩,⟨(R u94 (R u90 Z1539 90) 94),Z4884,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2543 49),Z5968,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z7319 u24 24) u88 88) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z705 94),Z4271,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5077,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2744 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,Z7746,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1004 92),Z4548,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2144,Z5320,Z2144,Z2144⟩,⟨(R (R Z2961 u89 89) u122 122),Z6783,(R (R Z2961 u89 89) u122 122),(R (R Z2961 u89 89) u122 122)⟩⟩,⟨⟨(R u102 Z293 102),Z3966,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1361,Z4771,Z1361,Z1361⟩,⟨Z2355,Z5626,Z2355,Z2355⟩,⟨Z3182,(R (R Z7136 u74 74) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z530 15),Z4142,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4920,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6028 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,Z7449,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),Z4320,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z5141,Z1923,Z1923⟩,⟨(R u102 Z2782 102),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3575,(R Z7797 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4362,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1983,Z5197,Z1983,Z1983⟩,⟨(R u63 Z2824 63),Z6538,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u100 Z187 100),Z3826,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1071,Z4654,Z1071,Z1071⟩,⟨(R u108 Z2218 108),Z5390,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3037 63),(R Z6901 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4020,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1436 90) 92),Z4801,(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),Z5746,(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,⟨(R u63 Z3237 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4194,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨(R Z1736 u36 36),Z4984,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2671 u36 36),(R (R Z6144 u74 74) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3420,(R (R Z7535 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u26 26),Z4468,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u48 Z2050 48),Z5255,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2865,(R (R Z6650 u104 104) u122 122),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1122 94),Z4706,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2300,Z5436,Z2300,Z2300⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6953 u24 24) u88 88),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4058,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z4851,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2530 113),Z5850,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3260 127),(R (R Z7291 u82 82) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4243,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u100 Z1800 100),Z5057,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2706 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,(R (R Z7555 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z961,Z4524,Z961,Z961⟩,⟨Z2122,Z5296,Z2122,Z2122⟩,⟨Z2912,(R (R Z6747 u74 74) u122 122),Z2912,Z2912⟩⟩,⟨⟨Z275,Z3903,Z275,Z275⟩,⟨(R Z1180 u88 88),Z4753,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,Z5491,Z2339,Z2339⟩,⟨(R u63 Z3140 63),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4118,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z4889,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u49 Z2547 49),(R (R Z5976 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3294 127),(R Z7387 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4286,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1887,Z5083,Z1887,Z1887⟩,⟨Z2755,Z6328,Z2755,Z2755⟩,⟨Z3531,(R Z7752 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z146,Z3767,Z146,Z146⟩,⟨(R (R Z1019 u82 82) u88 88),Z4622,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2154,Z5341,Z2154,Z2154⟩,⟨Z2976,(R (R Z6798 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z305 15),Z3978,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u92 Z1376 92),Z4777,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u48 Z2364 48),Z5688,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3194,(R (R (R Z7157 u74 74) u104 104) u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z545 79),Z4158,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z4929,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2621 113),(R (R Z6045 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R (R (R Z7493 u24 24) u88 88) u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),Z4327,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1958 102),Z5165,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2791 102),(R (R Z6385 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3589,(R Z7821 u104 104),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),Z4342,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1969 102),Z5175,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2798 102),(R (R Z6394 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z163 u36 36),Z3794,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1032,Z4630,Z1032,Z1032⟩,⟨(R Z2159 u44 44),Z5351,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2989 u26 26),(R (R (R Z6805 u24 24) u88 88) u122 122),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),Z3988,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z4784,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u102 Z2382 102),Z5727,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3203 u30 30),(R Z7179 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4170,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4937,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),Z6066,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z792 79),Z4424,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2015,Z5205,Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z6564,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3832,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,Z4664,Z1082,Z1082⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5397,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3057 127),Z6917,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z366,Z4032,Z366,Z366⟩,⟨(R u92 Z1445 92),Z4810,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u49 Z2510 49),Z5820,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),(R Z7251 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4210,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1755 102),Z5011,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u100 Z2683 100),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3439,(R (R Z7542 u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,Z4486,Z917,Z917⟩,⟨Z2089,Z5265,Z2089,Z2089⟩,⟨(R Z2881 u24 24),(R Z6700 u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R Z1151 u24 24),Z4730,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2314,Z5453,Z2314,Z2314⟩,⟨(R u108 (R u92 Z3107 92) 108),Z6998,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u1 Z414 1),Z4074,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z4857,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2535 113),Z5872,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z676,Z4254,Z676,Z676⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5068,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2727 113),(R Z6268 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,(R (R Z7564 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z969,Z4530,Z969,Z969⟩,⟨Z2133,Z5305,Z2133,Z2133⟩,⟨(R u49 Z2926 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z284,Z3927,Z284,Z284⟩,⟨(R Z1257 u26 26),Z4762,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2345,Z5502,Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4902,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),Z5998,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3317,(R (R Z7403 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),Z4302,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),Z5091,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2771,(R (R Z6361 u24 24) u88 88),Z2771,Z2771⟩,⟨Z3542,Z7766,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4348,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5184,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z6424 u89 89) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z173,Z3810,Z173,Z173⟩,⟨Z1048,Z4642,Z1048,Z1048⟩,⟨(R (R Z2187 u74 74) u122 122),Z5365,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u63 Z3019 63),(R Z6866 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4000,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 Z1429 92),Z4791,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u102 Z2392 102),Z5732,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u94 Z3218 94),(R Z7194 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z576,Z4184,Z576,Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4949,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R Z6076 u104 104),Z2652,Z2652⟩,⟨Z3392,(R (R Z7525 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4442,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2025 u104 104),Z5217,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6602 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3854,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4676,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u108 Z2278 108),Z5402,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3068,(R Z6933 u89 89),Z3068,Z3068⟩⟩,⟨⟨(R Z378 u24 24),Z4044,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1469 u30 30),Z4827,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2518 49),Z5835,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R (R Z7256 u82 82) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4228,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1783,Z5039,Z1783,Z1783⟩,⟨(R u100 Z2690 100),(R Z6204 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3456,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,Z4494,Z926,Z926⟩,⟨Z2107,Z5286,Z2107,Z2107⟩,⟨Z2896,Z6715,Z2896,Z2896⟩⟩,⟨⟨Z259,Z3882,Z259,Z259⟩,⟨Z1167,Z4740,Z1167,Z1167⟩,⟨(R Z2319 u47 47),Z5462,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3124,(R (R Z7049 u74 74) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4092,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1536 94),Z4880,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2540 113),Z5956,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7316 u24 24) u88 88),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z693,Z4268,Z693,Z693⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5073,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2738 113),Z6288,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,(R Z7734 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z980,Z4542,Z980,Z980⟩,⟨Z2141,Z5312,Z2141,Z2141⟩,⟨(R u49 Z2932 49),(R Z6772 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3950,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1355,Z4767,Z1355,Z1355⟩,⟨(R u48 Z2351 48),Z5601,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3166 127),(R (R Z7130 u74 74) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4132,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4914,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6016,Z2594,Z2594⟩,⟨Z3323,(R (R Z7408 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z742 79),Z4310,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1901 102),Z5116,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2778 u38 38),(R (R Z6368 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3560,(R (R Z7781 u104 104) u122 122),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z4358,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,Z5193,Z1977,Z1977⟩,⟨(R u63 Z2820 63),(R (R Z6448 u89 89) u122 122),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u100 Z183 100),Z3817,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1064,Z4649,Z1064,Z1064⟩,⟨(R (R Z2212 u44 44) u47 47),Z5370,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3030 63),(R (R Z6884 u74 74) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4007,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z4796,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5737,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4190,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1733 u36 36) u38 38),Z4959,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2665,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2665,Z2665⟩,⟨Z3412,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4452,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u48 Z2038 48),Z5240,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2859,(R Z6638 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1110 94),Z4700,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5415,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3092 u44 44),(R (R Z6950 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z401 u104 104),Z4052,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 Z1482 94),Z4838,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2527 113),Z5844,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z7287 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4236,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1797 100),Z5050,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2695,(R (R Z6232 u82 82) u122 122),Z2695,Z2695⟩,⟨Z3463,(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z949,Z4510,Z949,Z949⟩,⟨Z2116,Z5291,Z2116,Z2116⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z6734 u24 24) u74 74) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z271 u38 38),Z3886,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1176 u88 88),Z4750,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2329,Z5487,Z2329,Z2329⟩,⟨(R u63 Z3136 63),(R Z7062 u74 74),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z463,Z4100,Z463,Z463⟩,⟨(R u94 Z1540 94),Z4886,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2544 49),Z5970,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7356,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4272,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1871,Z5080,Z1871,Z1871⟩,⟨(R u113 Z2745 113),Z6312,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,(R Z7747 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1005 92),Z4550,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2145,Z5324,Z2145,Z2145⟩,⟨Z2966,(R (R (R Z6793 u24 24) u88 88) u89 89),Z2966,Z2966⟩⟩,⟨⟨Z294,Z3971,Z294,Z294⟩,⟨(R Z1364 u28 28),Z4772,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2358,Z5635,Z2358,Z2358⟩,⟨Z3185,(R Z7139 u74 74),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z531 15),Z4144,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1606,Z4921,Z1606,Z1606⟩,⟨(R u49 Z2598 49),(R Z6036 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z7475,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),Z4322,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1955 102),Z5143,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2787 102),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3577,(R (R Z7802 u104 104) u122 122),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4364,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1984,Z5200,Z1984,Z1984⟩,⟨(R u63 Z2826 63),Z6540,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z188,Z3828,Z188,Z188⟩,⟨Z1072,Z4656,Z1072,Z1072⟩,⟨(R u108 Z2219 108),Z5392,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3045 127),(R Z6902 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z349,Z4022,Z349,Z349⟩,⟨(R u92 Z1437 92),Z4802,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z5750,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 Z3238 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4196,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨(R Z1737 u38 38),Z4995,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2672 u36 36),(R (R Z6168 u74 74) u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3432,(R (R Z7536 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z886 u26 26),Z4470,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5256,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2871,(R (R Z6652 u104 104) u122 122),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4708,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2301,Z5443,Z2301,Z2301⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z6955 u24 24) u88 88),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4060,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u94 Z1528 94),Z4852,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2531 113),Z5851,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3261 127),(R (R Z7292 u82 82) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4244,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,Z5058,Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,(R (R (R Z7556 u24 24) u88 88) u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z964,Z4525,Z964,Z964⟩,⟨Z2125,Z5297,Z2125,Z2125⟩,⟨(R u49 Z2914 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z276,Z3907,Z276,Z276⟩,⟨Z1181,Z4755,Z1181,Z1181⟩,⟨Z2341,Z5492,Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4120,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z4891,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u49 Z2548 49),(R Z5978 u89 89),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),Z7392,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4290,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1891,Z5085,Z1891,Z1891⟩,⟨Z2757,(R Z6348 u122 122),Z2757,Z2757⟩,⟨Z3536,(R (R Z7753 u104 104) u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z147,Z3771,Z147,Z147⟩,⟨Z1023,Z4623,Z1023,Z1023⟩,⟨Z2155,Z5345,Z2155,Z2155⟩,⟨Z2977,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z308 15),Z3980,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1393 u89 89),Z4779,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2367,Z5690,Z2367,Z2367⟩,⟨Z3198,(R Z7159 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),Z4160,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u92 Z1644 92) 94),Z4930,(R u94 (R u92 Z1644 92) 94),(R u94 (R u92 Z1644 92) 94)⟩,⟨(R u113 Z2622 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3357,(R (R (R (R Z7494 u24 24) u88 88) u89 89) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),Z4328,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1959 102),Z5167,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2793 102),(R (R Z6388 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3591,(R (R Z7822 u104 104) u122 122),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),Z4343,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1970 102),Z5176,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2799 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z164 u36 36),Z3795,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1037,Z4632,Z1037,Z1037⟩,⟨(R u108 Z2163 108),Z5352,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2990 u26 26),Z6842,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z318 15),Z3990,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u92 Z1425 92),Z4786,(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u102 Z2383 102),Z5729,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3211,(R (R Z7181 u82 82) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z562,Z4172,Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4940,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z6068,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R (R Z7522 u24 24) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z810 u112 112),Z4426,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2016,Z5206,Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z6568 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3842,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1083,Z4668,Z1083,Z1083⟩,⟨(R u108 Z2271 108),Z5398,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3061 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z371,Z4038,Z371,Z371⟩,⟨Z1447,Z4811,Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z5821,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),(R Z7253 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4212,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1756 102),Z5029,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2684,(R (R Z6184 u82 82) u89 89),Z2684,Z2684⟩,⟨Z3451,(R (R Z7543 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z922,Z4488,Z922,Z922⟩,⟨Z2095,Z5266,Z2095,Z2095⟩,⟨(R Z2883 u24 24),(R Z6712 u122 122),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨(R Z1153 u24 24),Z4732,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2316 u47 47),Z5457,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u108 Z3114 108),(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4076,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z4858,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2536 113),(R Z5886 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7312 u24 24) u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z678,Z4262,Z678,Z678⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5070,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2731 113),Z6272,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R (R (R Z7565 u24 24) u88 88) u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,Z4532,Z970,Z970⟩,⟨Z2134,Z5306,Z2134,Z2134⟩,⟨(R u49 Z2927 49),Z6769,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3930,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1259 u26 26),Z4763,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,Z5506,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4127,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4904,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),Z6000,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),Z4303,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,Z5095,Z1897,Z1897⟩,⟨(R Z2774 u38 38),(R (R Z6362 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3543,(R Z7767 u122 122),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3617,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z761 15),Z4350,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5186,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u63 Z2811 63),(R Z6428 u89 89),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u100 Z174 100),Z3811,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1052,Z4644,Z1052,Z1052⟩,⟨Z2189,Z5366,Z2189,Z2189⟩,⟨(R u63 Z3023 63),(R Z6873 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4002,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u92 Z1430 92),Z4792,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u102 Z2394 102),Z5733,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u94 Z3219 94),(R Z7198 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z586 u28 28),Z4186,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4950,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2654,Z6080,Z2654,Z2654⟩,⟨Z3395,(R (R Z7527 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4444,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2027 u104 104),Z5219,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6604 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4684,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5405,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3071,(R Z6945 u122 122),Z3071,Z3071⟩⟩,⟨⟨Z380,Z4046,Z380,Z380⟩,⟨(R Z1470 u30 30),Z4831,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2524 49),Z5836,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4230,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u36 36),Z5040,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2691,(R (R Z6208 u82 82) u104 104),Z2691,Z2691⟩,⟨Z3458,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z937,Z4496,Z937,Z937⟩,⟨Z2108,Z5287,Z2108,Z2108⟩,⟨(R Z2906 u104 104),(R (R Z6717 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z261,Z3883,Z261,Z261⟩,⟨Z1168,Z4743,Z1168,Z1168⟩,⟨Z2326,Z5463,Z2326,Z2326⟩,⟨(R u63 Z3125 63),(R (R (R Z7052 u74 74) u82 82) u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4094,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z4881,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨Z2541,(R Z5962 u82 82),Z2541,Z2541⟩,⟨(R u63 Z3271 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4269,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1860 100),Z5075,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2739 113),(R Z6292 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3510,(R Z7740 u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z986,Z4544,Z986,Z986⟩,⟨Z2142,Z5315,Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z6775,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3954,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1356,Z4768,Z1356,Z1356⟩,⟨(R u48 Z2352 48),Z5607,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3175,(R Z7131 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),Z4138,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4916,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),Z6022,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R (R Z7409 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),Z4312,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1905 102),Z5135,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2779 u38 38),(R (R Z6370 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3561,Z7783,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4359,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1978,Z5195,Z1978,Z1978⟩,⟨(R u63 Z2821 63),Z6534,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u100 Z185 100),Z3820,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1065,Z4651,Z1065,Z1065⟩,⟨(R (R Z2214 u44 44) u47 47),Z5371,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3031 63),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4008,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1434 90) 92),Z4797,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5740,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4191,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1734 u36 36) u38 38),Z4963,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),(R (R (R Z6116 u24 24) u74 74) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3417,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z876,Z4460,Z876,Z876⟩,⟨(R u48 Z2039 48),Z5244,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2860,(R Z6640 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1111 94),Z4702,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R (R u108 Z2291 108) u112 112),Z5416,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R Z3093 u28 28),(R (R Z6951 u24 24) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4054,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 Z1483 94),Z4841,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2528 113),Z5845,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3258 127),(R Z7288 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4241,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1798 100),Z5054,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,Z6236,Z2700,Z2700⟩,⟨Z3464,(R (R Z7553 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z950,Z4512,Z950,Z950⟩,⟨Z2119,Z5293,Z2119,Z2119⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6738 u74 74),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z272 u38 38),Z3895,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1177 u88 88),Z4751,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2331,Z5488,Z2331,Z2331⟩,⟨(R u63 Z3137 63),(R (R Z7067 u74 74) u122 122),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z470,Z4102,Z470,Z470⟩,⟨(R u94 Z1541 94),Z4887,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2545 49),(R (R Z5973 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),(R Z7361 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4282,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1885,Z5081,Z1885,Z1885⟩,⟨Z2750,Z6314,Z2750,Z2750⟩,⟨Z3527,(R Z7748 u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,⟨Z1006,Z4552,Z1006,Z1006⟩,⟨Z2146,Z5326,Z2146,Z2146⟩,⟨Z2968,(R (R Z6796 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨Z300,Z3974,Z300,Z300⟩,⟨(R Z1366 u28 28),Z4773,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 Z2360 48),Z5637,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3188,(R Z7146 u74 74),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z539 79),Z4146,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z4922,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2609 49),Z6040,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3328,(R (R (R Z7491 u24 24) u88 88) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z747 79),Z4325,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1956 102),Z5145,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2789 102),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3578,Z7804,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z785 79),Z4366,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1989,Z5201,Z1989,Z1989⟩,⟨Z2829,(R Z6542 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z1074,Z4661,Z1074,Z1074⟩,⟨(R u108 Z2223 108),Z5394,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3049 127),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z353,Z4024,Z353,Z353⟩,⟨(R u92 Z1438 92),Z4805,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u48 (R Z2478 u47 47) 48),Z5751,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 Z3241 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4202,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z5004,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R Z2673 u36 36),(R Z6172 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3433,(R (R Z7537 u24 24) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z887,Z4472,Z887,Z887⟩,⟨Z2083,Z5260,Z2083,Z2083⟩,⟨Z2873,Z6660,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,Z4724,Z1129,Z1129⟩,⟨Z2303,Z5447,Z2303,Z2303⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z6956 u24 24) u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,⟨(R u94 Z1529 94),Z4853,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2532 113),Z5852,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4246,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5062,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2713 49),(R Z6244 u89 89),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3489,(R (R Z7561 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3724,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z965,Z4526,Z965,Z965⟩,⟨Z2128,Z5300,Z2128,Z2128⟩,⟨(R u49 Z2917 49),(R Z6754 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3911,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1247,Z4757,Z1247,Z1247⟩,⟨Z2342,Z5493,Z2342,Z2342⟩,⟨(R u127 Z3152 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4122,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z4893,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2549 49),Z5990,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z7398 u24 24) u88 88) u89 89),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4294,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1892 u38 38),Z5086,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2764,(R (R (R Z6349 u24 24) u88 88) u89 89),Z2764,Z2764⟩,⟨Z3538,Z7755,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z152,Z3773,Z152,Z152⟩,⟨Z1025,Z4624,Z1025,Z1025⟩,⟨Z2156,Z5346,Z2156,Z2156⟩,⟨Z2979,(R (R Z6802 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z309 15),Z3982,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4781,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u102 Z2379 102),Z5691,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R Z3199 u30 30),(R (R Z7162 u74 74) u122 122),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4162,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u92 Z1645 92) 94),Z4934,(R u94 (R u92 Z1645 92) 94),(R u94 (R u92 Z1645 92) 94)⟩,⟨(R u113 Z2624 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,(R (R (R Z7497 u24 24) u88 88) u89 89),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),Z4338,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1960 102),Z5169,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2794,(R (R Z6389 u24 24) u88 88),Z2794,Z2794⟩,⟨Z3593,(R (R Z7832 u104 104) u122 122),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z4344,Z758,Z758⟩,⟨(R (R u102 Z1971 102) u104 104),Z5177,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2801,(R (R (R Z6398 u24 24) u88 88) u122 122),Z2801,Z2801⟩⟩,⟨⟨(R Z165 u36 36),Z3799,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1038,Z4638,Z1038,Z1038⟩,⟨(R u108 Z2164 108),Z5360,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2991 u26 26),(R Z6847 u122 122),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z3992,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 Z1427 92),Z4787,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2384,Z5730,Z2384,Z2384⟩,⟨(R u94 Z3212 94),(R Z7184 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z565,Z4178,Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4941,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z6070,Z2645,Z2645⟩,⟨Z3378,(R (R Z7523 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,Z4428,Z811,Z811⟩,⟨Z2022,Z5207,Z2022,Z2022⟩,⟨(R u127 Z2846 127),Z6596,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3847,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1086,Z4672,Z1086,Z1086⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5400,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3062 127),Z6929,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4040,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1464,Z4812,Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z5822,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R Z7254 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4224,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1765,Z5033,Z1765,Z1765⟩,⟨(R u100 Z2685 100),(R Z6196 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3452,(R (R Z7544 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z924,Z4490,Z924,Z924⟩,⟨Z2096,Z5267,Z2096,Z2096⟩,⟨(R Z2884 u24 24),(R Z6713 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z255,Z3880,Z255,Z255⟩,⟨(R Z1154 u24 24),Z4733,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2317 u47 47),Z5459,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u108 (R u92 Z3116 92) 108),(R (R Z7043 u74 74) u82 82),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u1 Z420 1),Z4078,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 Z1534 94),Z4876,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2537 113),(R (R Z5898 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,Z4264,Z689,Z689⟩,⟨(R u100 Z1854 100),Z5071,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2732 113),Z6280,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R (R (R Z7566 u24 24) u88 88) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z973,Z4534,Z973,Z973⟩,⟨Z2135,Z5310,Z2135,Z2135⟩,⟨(R u49 Z2929 49),Z6770,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z287,Z3931,Z287,Z287⟩,⟨(R Z1260 u26 26),Z4765,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,Z5507,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4128,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4905,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R Z6002 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3320,(R (R Z7405 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z738 15),Z4306,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1899 102),Z5099,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2776 u38 38),(R (R Z6364 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3553,(R Z7768 u122 122),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3618,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4352,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1975 102),Z5190,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2814 63),(R Z6438 u89 89),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u100 Z177 100),Z3813,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1053,Z4646,Z1053,Z1053⟩,⟨(R (R Z2210 u44 44) u47 47),Z5367,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u63 Z3024 63),Z6878,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4004,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z4793,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2397 u112 112),Z5735,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u94 Z3223 94),(R (R (R (R Z7202 u24 24) u82 82) u88 88) u89 89),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z587 u44 44),Z4188,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4951,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2656,Z6096,Z2656,Z2656⟩,⟨Z3397,(R (R Z7528 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4448,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2028 u104 104),Z5220,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),Z6616,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4690,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5409,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3073,(R (R (R Z6946 u24 24) u88 88) u89 89),Z3073,Z3073⟩⟩,⟨⟨Z390,Z4048,Z390,Z390⟩,⟨(R Z1471 u30 30),Z4832,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2525 113),Z5840,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),(R Z7279 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4232,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1789 u36 36),Z5041,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2692 100),(R Z6220 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3460,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3706,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z940,Z4502,Z940,Z940⟩,⟨Z2110,Z5289,Z2110,Z2110⟩,⟨(R Z2907 u88 88),Z6728,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z264,Z3884,Z264,Z264⟩,⟨Z1171,Z4744,Z1171,Z1171⟩,⟨Z2327,Z5481,Z2327,Z2327⟩,⟨(R u63 Z3127 63),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4096,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z4882,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2542 49),(R Z5964 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7318 u24 24) u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4270,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5076,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2743 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3517,(R Z7741 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z992 u24 24) u28 28),Z4546,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2143,Z5316,Z2143,Z2143⟩,⟨(R u113 Z2955 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3955,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1357,Z4769,Z1357,Z1357⟩,⟨Z2354,Z5625,Z2354,Z2354⟩,⟨Z3177,(R Z7133 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),Z4140,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4918,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2596 49),Z6024,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),Z4318,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1906 102),Z5140,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2781,(R (R Z6372 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3572,Z7792,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4360,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1980,Z5196,Z1980,Z1980⟩,⟨(R u63 Z2823 63),Z6536,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u100 Z186 100),Z3823,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1070,Z4652,Z1070,Z1070⟩,⟨(R u108 Z2217 108),Z5372,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3036 63),(R Z6897 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4018,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1435 90) 92),Z4798,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),Z5744,(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,⟨(R u63 Z3234 63),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4192,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z1735 u36 36) u38 38),Z4980,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),(R (R Z6142 u74 74) u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3418,(R (R Z7533 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z877,Z4466,Z877,Z877⟩,⟨Z2040,Z5251,Z2040,Z2040⟩,⟨Z2862,(R Z6648 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1112,Z4704,Z1112,Z1112⟩,⟨Z2295,Z5417,Z2295,Z2295⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R (R Z6952 u24 24) u88 88) u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4056,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1499 u89 89),Z4843,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u113 Z2529 113),Z5846,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3259 127),(R Z7290 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4242,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1799 100),Z5055,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2701 49),(R (R Z6237 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3465,(R (R Z7554 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,Z4522,Z960,Z960⟩,⟨Z2121,Z5295,Z2121,Z2121⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6742 u74 74),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z273 u38 38),Z3902,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1179 u88 88),Z4752,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,Z5489,Z2338,Z2338⟩,⟨(R u63 Z3139 63),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z472,Z4112,Z472,Z472⟩,⟨(R u94 Z1542 94),Z4888,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2546 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R Z7380 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4284,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1886,Z5082,Z1886,Z1886⟩,⟨Z2753,(R Z6322 u104 104),Z2753,Z2753⟩,⟨Z3528,(R Z7750 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R u92 Z1016 92),Z4621,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2153,Z5340,Z2153,Z2153⟩,⟨Z2971,(R (R Z6797 u24 24) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z302 15),Z3976,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 Z1375 92),Z4776,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u48 Z2361 48),Z5640,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3189,(R (R Z7152 u74 74) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z543 79),Z4148,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1629 u28 28) u30 30),Z4926,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2610 49),Z6042,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3351,(R (R (R Z7492 u24 24) u88 88) u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),Z4326,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1957 102),Z5147,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2790,(R (R Z6380 u24 24) u88 88),Z2790,Z2790⟩,⟨Z3579,(R Z7819 u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),Z4368,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2001 u47 47),Z5202,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2834 127),(R Z6544 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1075,Z4662,Z1075,Z1075⟩,⟨(R u108 Z2224 108),Z5395,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3051 127),(R Z6913 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z357,Z4028,Z357,Z357⟩,⟨(R u92 Z1439 92),Z4806,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z5817,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z618,Z4204,Z618,Z618⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5005,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2678,(R (R (R Z6177 u24 24) u82 82) u88 88),Z2678,Z2678⟩,⟨Z3434,(R (R (R Z7538 u24 24) u88 88) u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z888 u26 26),Z4482,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2084,Z5261,Z2084,Z2084⟩,⟨Z2876,Z6668,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z4726,Z1148,Z1148⟩,⟨Z2304,Z5449,Z2304,Z2304⟩,⟨(R u108 Z3105 108),(R (R Z6957 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 Z1530 94),Z4854,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2533 113),Z5861,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R (R (R Z7307 u24 24) u88 88) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z669,Z4250,Z669,Z669⟩,⟨(R u100 Z1847 100),Z5065,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2717 49),Z6256,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3491,(R (R Z7562 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z966,Z4527,Z966,Z966⟩,⟨Z2130,Z5302,Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3915,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1248,Z4760,Z1248,Z1248⟩,⟨Z2343,Z5496,Z2343,Z2343⟩,⟨(R u127 Z3153 127),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4124,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 Z1546 94),Z4897,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2550 49),Z5992,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3299 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4296,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1893 u38 38),Z5087,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2766,(R (R (R Z6350 u24 24) u88 88) u89 89),Z2766,Z2766⟩,⟨Z3539,(R Z7758 u122 122),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z153,Z3774,Z153,Z153⟩,⟨Z1027,Z4626,Z1027,Z1027⟩,⟨(R Z2157 u44 44),Z5349,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2987 u26 26),(R (R Z6803 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),Z3984,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u92 (R u90 Z1422 90) 92),Z4782,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2380,Z5699,Z2380,Z2380⟩,⟨(R Z3200 u30 30),(R (R Z7169 u74 74) u122 122),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),Z4164,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,Z4935,Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6062,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,(R (R (R Z7498 u24 24) u88 88) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),Z4340,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1967 102),Z5171,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2795 102),(R (R Z6390 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3594,(R Z7839 u122 122),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36093 ok36093)
