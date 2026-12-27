import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s39625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 107764488110136) (lf 57349)) (node (lf 188431) (lf 13422362659) (lf 188431) (lf 188431)) (node (lf 127007486173319) (lf 7600959377255090946100) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 16375513183) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778631) (lf 3162443) (lf 7231970447087142141994) (lf 10268778631)) (node (lf 15772115115) (lf 112162266054672) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871749) (lf 13691846728) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 111057050501194) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 3178869) (lf 909834883042984004) (lf 1204243)) (node (lf 134702859460757) (lf 98966247473176) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698602707) (lf 9298276025712291807322) (lf 14698602707) (lf 14698602707)) (node (lf 13872528070710259515496) (lf 7231970428395444469768) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31338296188949) (lf 107212853067804) (lf 31338296188949) (lf 31338296188949)) (node (lf 8389107771) (lf 8265042150715703230492) (lf 8389107771) (lf 8389107771)) (node (lf 1567305453124927516) (lf 1062926485121916940) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 974959) (lf 108861583835156) (lf 974959) (lf 974959)))) (node (node (node (lf 1597575) (lf 3309863) (lf 129754989428796) (lf 1597575)) (node (lf 1564815) (lf 1008919579315667022) (lf 1564815) (lf 1564815)) (node (lf 57729259970569) (lf 9298167918430513791028) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621361843598311496) (lf 1004403883919212594) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 9597722763) (lf 3227987) (lf 7453331383668640809016) (lf 9597722763)) (node (lf 1360112928808026126) (lf 981894675969933328) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 44535523106831) (lf 123158724870216) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846315699) (lf 1062972121699680338) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 3506557) (lf 1044949469739319376) (lf 14161436819)) (node (lf 135802102669479) (lf 9150485864056349065240) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443285653) (lf 1004396184519131144) (lf 16443285653) (lf 16443285653)) (node (lf 9445854497302812360888) (lf 8707754990291166740488) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12416458905) (lf 1008913529384468508) (lf 12416458905) (lf 12416458905)) (node (lf 16980091061) (lf 9150548916650155622428) (lf 16980091061) (lf 16980091061)) (node (lf 106390194929471084095471648) (lf 909808494965243924) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 7748479269057321205780) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3506485) (lf 134153707094086) (lf 13221568645)) (node (lf 123156108116120) (lf 15033720928) (lf 123156108116120) (lf 123156108116120)) (node (lf 114912455598217) (lf 8265069186607118663734) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181262891) (lf 1098983324787834936) (lf 7181262891) (lf 7181262891))) (node (node (lf 1206980094170578948) (lf 3277149) (lf 7748569360841078079544) (lf 1206980094170578948)) (node (lf 102816619585683) (lf 1117005965339246608) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532684431) (lf 1008926176989413466) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664576181) (lf 7231790284410349322248) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312403) (lf 107214597963792) (lf 10537312403) (lf 10537312403)) (node (lf 8120639541) (lf 9298122867041077215256) (lf 8120639541) (lf 8120639541)) (node (lf 15101255881) (lf 74773166784520) (lf 15101255881) (lf 15101255881)) (node (lf 16846119099) (lf 91268860657676) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 138551552344110) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 12214255662) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 12819251250) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 108862791794726) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 15570108508) (lf 11208302727)) (node (lf 1035927981061849222) (lf 1008889885857349648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 1008918479200059450) (lf 129206509478091) (lf 129206509478091)) (node (lf 200119438647402) (lf 1062957271447494724) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 5301723143) (lf 3342691) (lf 7674737350748855124028) (lf 5301723143)) (node (lf 33538930286613) (lf 8043483061248158040088) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573321) (lf 123159127523406) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986896983) (lf 129751499767816) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691175955) (lf 878287699444989976) (lf 3691175955) (lf 3691175955)) (node (lf 11585104750433446281242) (lf 7896017197248293535772) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 67626206978123) (lf 1004403881369075724) (lf 67626206978123) (lf 67626206978123)) (node (lf 139105067180221) (lf 7674674273965792755724) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103914386186389) (lf 900827140340645946) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758931077) (lf 1117015860944044078) (lf 13758931077) (lf 13758931077)) (node (lf 7047258181) (lf 13960208464) (lf 7047258181) (lf 7047258181)) (node (lf 3457291) (lf 11409260586) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 90119) (lf 3522841) (lf 115461069619256) (lf 90119)) (node (lf 1319067) (lf 1117002671837872200) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 9298059832039456702516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 936839988334166054) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187370117) (lf 3293515) (lf 882798991627550762) (lf 110511187370117)) (node (lf 1400973) (lf 1135006070465789968) (lf 1400973) (lf 1400973)) (node (lf 114912724033677) (lf 8043708267617806041160) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986913395) (lf 945870283775557712) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 3309941) (lf 945863680062013508) (lf 5570207763)) (node (lf 1098981675319574676) (lf 7600878297068635340824) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14698569875) (lf 138555109113976) (lf 14698569875) (lf 14698569875)) (node (lf 13872528070710125199416) (lf 8560136001704948105224) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428896601853558792) (lf 837759151358033948) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074909) (lf 963882480913006620) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 14966489108) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 9932865556) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335443) (lf 3244331) (lf 114362363281476) (lf 1335443)) (node (lf 2214830097) (lf 981902379597906006) (lf 2214830097) (lf 2214830097)) (node (lf 114912455614661) (lf 9150422830154240180278) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 1099000916571226162) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 3359063) (lf 8707709980683172020280) (lf 11476787339)) (node (lf 1466419) (lf 1135017065582231568) (lf 1466419) (lf 1466419)) (node (lf 100948774286038799349235726) (lf 138551887888456) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867123) (lf 127550328922204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 29138736029715) (lf 3408255) (lf 9003056057440805912656) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 981896879154085912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 846751503112175624) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 8560226073697495678984) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378259) (lf 1135014318951071772) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 123155772080156) (lf 1564859) (lf 1564859)) (node (lf 17248821409) (lf 1004418175557320724) (lf 17248821409) (lf 17248821409)) (node (lf 8658067553) (lf 8560172037099036901396) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 882786900221427845) (lf 3359035) (lf 127556905664586) (lf 882786900221427845)) (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 15638077641) (lf 123157516910646) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 945859282216828988) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472331) (lf 3375457) (lf 1044936275599786040) (lf 13758472331)) (node (lf 6863008549520194945170) (lf 1117010363385823248) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125265038) (lf 15034056800) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028021) (lf 91268592222216) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537345173) (lf 13691805712) (lf 10537345173) (lf 10537345173)) (node (lf 101717107974297) (lf 123155503644696) (lf 101717107974297) (lf 101717107974297)) (node (lf 2040033) (lf 1062954524547579912) (lf 2040033) (lf 2040033)) (node (lf 70926889558125) (lf 103363488743436) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286173) (lf 12080930868) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 112163608395822) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 12819333180) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 11140825126) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 134155988795496) (lf 11208417415)) (node (lf 12416508041) (lf 810733698323546128) (lf 12416508041) (lf 12416508041)) (node (lf 129206375243915) (lf 8043744288718243676218) (lf 129206375243915) (lf 129206375243915)) (node (lf 16980484331) (lf 945864786217418822) (lf 16980484331) (lf 16980484331))) (node (node (lf 113259295359110) (lf 3309929) (lf 936852082760745020) (lf 113259295359110)) (node (lf 11363464596172608782356) (lf 9297861658262689251352) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 114912791199944) (lf 138552290541646) (lf 114912791199944) (lf 114912791199944)) (node (lf 16712130791) (lf 7305676339897124077576) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 900827138058944536) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393267) (lf 100066027552796) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 909832137485139980) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104664527037) (lf 846753701934104588) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6936696433977169445004) (lf 981886984287633466) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 47834057990151) (lf 7379517383576880857140) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 14093639762) (lf 15906709733) (lf 15906709733)) (node (lf 3260685) (lf 101167015591986) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 134152767569976) (lf 1106053)) (node (lf 1826977) (lf 123158993854560) (lf 1826977) (lf 1826977)) (node (lf 44535120453701) (lf 13691682868) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 122606687322150) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3457359) (lf 909820589391822890) (lf 1138699)) (node (lf 1548429) (lf 1135007169977434128) (lf 1548429) (lf 1548429)) (node (lf 936861435992506508) (lf 8043744296414825070664) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7718199347) (lf 1044949475577888848) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 3449251) (lf 8560199086184591867974) (lf 10134659219)) (node (lf 30239992635415) (lf 918836588765986840) (lf 30239992635415) (lf 30239992635415)) (node (lf 2007251) (lf 1004379691844468744) (lf 2007251) (lf 2007251)) (node (lf 16712130745) (lf 8560172030501967134728) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268893333) (lf 112161126055964) (lf 10268893333) (lf 10268893333)) (node (lf 11658900734477227950108) (lf 1117004868243882012) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 778319) (lf 1004400583371014164) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 8560054943508725055508) (lf 2056439) (lf 2056439)))) (node (node (node (lf 872488965) (lf 3506479) (lf 129755526299716) (lf 872488965)) (node (lf 270361) (lf 14362894422) (lf 270361) (lf 270361)) (node (lf 14027399367) (lf 109963377180726) (lf 14027399367) (lf 14027399367)) (node (lf 16712016073) (lf 1004411580903374904) (lf 16712016073) (lf 16712016073))) (node (node (lf 13624500363) (lf 3539287) (lf 8560172056890246201400) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 123158993305616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912858300615) (lf 13826097230) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936103172250681396) (lf 5460866824533992112136) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10182836931263069331474) (lf 138551552344099) (lf 9003074072938827055186) (lf 10182836931263069331474)) (node (lf 1515577) (lf 7896134288639582126104) (lf 1515577) (lf 1515577)) (node (lf 16577650887) (lf 1004411577682149384) (lf 16577650887) (lf 16577650887)) (node (lf 16980599027) (lf 1098953083654471688) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644171) (lf 109964249595950) (lf 3959644171) (lf 3959644171)) (node (lf 1441222253529727008) (lf 138548935098396) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 942181) (lf 1062972117538930708) (lf 942181) (lf 942181)) (node (lf 1056865) (lf 8560226080294565445652) (lf 1056865) (lf 1056865)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 13959397456) (lf 4764803079)) (node (lf 56628540203047) (lf 16913031292) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560226109437932765320) (lf 138550679928886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250187) (lf 1098981670956818492) (lf 16846250187) (lf 16846250187))) (node (node (lf 13758603405) (lf 3490145) (lf 9003056044246666379320) (lf 13758603405)) (node (lf 8929061901273685835922) (lf 1135030259721961488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 16913105020) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980549861) (lf 103363220307976) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516339626117) (lf 119859854393360) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 138548666662936) (lf 12416622745) (lf 12416622745)) (node (lf 2039961) (lf 666609717040283660) (lf 2039961) (lf 2039961)) (node (lf 68727329366077) (lf 114358605185036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537050976269) (lf 900827140072210486) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 1671214) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 13154115652) (lf 1990891) (lf 1990891)) (node (lf 3408135) (lf 97867943788586) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1122313) (lf 3342661) (lf 7674692302657953431590) (lf 1122313)) (node (lf 1908921) (lf 1008892084880637968) (lf 1908921) (lf 1908921)) (node (lf 8634058124478226456770) (lf 9298167921729048674362) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906676941) (lf 108858027245638) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143082815497) (lf 3195245) (lf 1044938474623041596) (lf 18143082815497)) (node (lf 101716973740181) (lf 1008889885857529880) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 9150566962934502342742) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 801715506637062152) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 981891931351760920) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 918836589034422300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126021967331868826) (lf 945860934504169484) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606910140) (lf 9002947933666353479692) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 846763051944411276) (lf 13087752250) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 9150404814656219037748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 1826908) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 111062620389426) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 114361826410556) (lf 1597573)) (node (lf 1826971) (lf 138552156905596) (lf 1826971) (lf 1826971)) (node (lf 44535120453641) (lf 117659824472116) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 1004403883382341674) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2885804043) (lf 3244369) (lf 882803389674061874) (lf 2885804043)) (node (lf 129754989936780) (lf 1008908577555300368) (lf 129754989936780) (lf 129754989936780)) (node (lf 1062963875027648652) (lf 8265123239698251857992) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16443662515) (lf 115455097012306) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 3219847) (lf 8707908146763358076998) (lf 12013723795)) (node (lf 11437512781245968597014) (lf 918844285347495960) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16443400341) (lf 9127583752) (lf 16443400341) (lf 16443400341)) (node (lf 16712114361) (lf 7674737322161552801800) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805780629) (lf 963877533110681628) (lf 10805780629) (lf 10805780629)) (node (lf 12685107357) (lf 9150512887853136592924) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 1004410478975811604) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 828743701471100948) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 115462009143366) (lf 4630618117)) (node (lf 794657) (lf 14631067738) (lf 794657) (lf 794657)) (node (lf 13490512009) (lf 981896881167351862) (lf 13490512009) (lf 13490512009)) (node (lf 7315742795) (lf 945857083193573432) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559941) (lf 3490139) (lf 891813887463702584) (lf 15944059559941)) (node (lf 133602945179827) (lf 963883575726948368) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858267791) (lf 1008923977966157910) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028083) (lf 630578720796672008) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321931657363) (lf 13086605328) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825655833) (lf 9150512885654113337368) (lf 3825655833) (lf 3825655833)) (node (lf 1843415) (lf 936823495659749384) (lf 1843415) (lf 1843415)) (node (lf 16846315739) (lf 6789068428839538032652) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 376867) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 927840484519739438) (lf 565315) (lf 565315)) (node (lf 942187) (lf 14966636582) (lf 942187) (lf 942187)) (node (lf 141304157634784) (lf 93469628776486) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 14093615186) (lf 4765048839)) (node (lf 12282290311) (lf 819738698689216528) (lf 12282290311) (lf 12282290311)) (node (lf 12175328513094792527882) (lf 109963645616186) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941613) (lf 1004418178778546244) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3195235) (lf 7674728343549600366652) (lf 5301739535)) (node (lf 64325255864371) (lf 6715317487938654404632) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396644407632502259728) (lf 9298122896727891165262) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9298276040563618513076) (lf 114358336749576) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6641530511650192507012) (lf 1597456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1531963) (lf 6715425576528734748700) (lf 1531963) (lf 1531963)) (node (lf 1117015867253129368) (lf 14966423564) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 114852675792889672658288700) (lf 129751768203276) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 13087719478) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 112713432342661) (lf 14362001454) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 14966898758) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 108863060230186) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 891803991859052582) (lf 9739988966106397196292)) (node (lf 32438747488267) (lf 376848) (lf 32438747488267) (lf 32438747488267)) (node (lf 8634058124478159274122) (lf 927853686846767176) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 1099000917913403462) (lf 7449960527) (lf 7449960527))) (node (node (lf 10035389073414974177288) (lf 3342701) (lf 7453376426261984362564) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 7379508360984463310872) (lf 134702322573461) (lf 134702322573461)) (node (lf 12470512453668972421186) (lf 138552827412566) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 7674674271766769500168) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 13087473688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 9297996768450533867548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555816989) (lf 76972190040076) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 97866467393556) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 927851487487967304) (lf 778273) (lf 778273)) (node (lf 127007486189767) (lf 8264979113515059462196) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449944167) (lf 15839256684) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 127555295051826) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 108863999754296) (lf 90117)) (node (lf 778263) (lf 13423108168) (lf 778263) (lf 778263)) (node (lf 127008023044231) (lf 8043681235024925491252) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 16376389748) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370119) (lf 3195211) (lf 9002857878166480322602) (lf 110511187370119)) (node (lf 15771984011) (lf 927840484519739408) (lf 15771984011) (lf 15771984011)) (node (lf 112713566560397) (lf 1117004871196672072) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 1062960569982378058) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 3195253) (lf 9002920942854914785348) (lf 1543675923)) (node (lf 846777897163571348) (lf 9150395792063801491480) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16309215443) (lf 136354475212896) (lf 16309215443) (lf 16309215443)) (node (lf 13872528070710259515448) (lf 7305757404690416893960) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759285257) (lf 810737553593761820) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 109961632350236) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861148) (lf 1098983321835044876) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974943) (lf 111060607123476) (lf 974943) (lf 974943)))) (node (node (node (lf 1204363) (lf 3326247) (lf 134153036005436) (lf 1204363)) (node (lf 8191210140627507527822) (lf 13825761358) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729796874249) (lf 136351522422836) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361843598295112) (lf 1004410480989077554) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10403029131) (lf 3277139) (lf 7674692312553558081592) (lf 10403029131)) (node (lf 1360147563759878158) (lf 1008916274136809488) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 61028197556295) (lf 9150593976835685220424) (lf 61028197556295) (lf 61028197556295)) (node (lf 16309182643) (lf 1098993770618060882) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 1062963868517236816) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9298059816646293913624) (lf 100617327796375) (lf 100617327796375)) (node (lf 134154513055892) (lf 1004400582565707784) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 909801897694150664) (lf 2056315) (lf 2056315))) (node (node (lf 12416393353) (lf 10940022812) (lf 12416393353) (lf 12416393353)) (node (lf 139100905971869) (lf 9298122869240100470812) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976450596896) (lf 1004413777510744084) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445859000902036996286) (lf 846758099980615700) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 114362765934666) (lf 10000375941)) (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 15638012101) (lf 9150512902146787754038) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133265261412394) (lf 1099000916973879352) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1206980094371930116) (lf 3293533) (lf 936849883737489464) (lf 1206980094371930116)) (node (lf 133603213631667) (lf 1135020364117164048) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125297862) (lf 14631403610) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662517) (lf 7305577260705321746440) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925139) (lf 102265520603152) (lf 12147925139) (lf 12147925139)) (node (lf 66524279119897) (lf 8265123213309972791320) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101255833) (lf 122604674056200) (lf 15101255833) (lf 15101255833)) (node (lf 9298289549712696230074) (lf 93467883945996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 837768497676632116) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 1116992771199516718) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 14966734898) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 111061815083046) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 15838576732) (lf 13355786375)) (node (lf 1515687) (lf 10200743952) (lf 1515687) (lf 1515687)) (node (lf 113813212455051) (lf 13691732026) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639378441399517284) (lf 1099000917779185732) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301985295) (lf 3178857) (lf 8560181066288524214332) (lf 5301985295)) (node (lf 64325524332597) (lf 8264843990133075312664) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709085556937) (lf 9150593980134220103758) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798647) (lf 134149546344456) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659603) (lf 878300893584719896) (lf 5838659603) (lf 5838659603)) (node (lf 11585104750433446215706) (lf 8264952078723155656732) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 104576584825608357357961242) (lf 846753702135431180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719085) (lf 828739303424589836) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 112162669617210) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412634141899923931268) (lf 16643981358) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 13959422032) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 127554758180906) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 12348784696) (lf 155655)) (node (lf 1319063) (lf 113263389466702) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 963882482523619380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 945847187588923430) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490004101) (lf 3342667) (lf 8560172049193664806954) (lf 13490004101)) (node (lf 1941675) (lf 900819985864507408) (lf 1941675) (lf 1941675)) (node (lf 130306155323533) (lf 8265069196502723313736) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679251) (lf 1004418179583852624) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422773267) (lf 3252619) (lf 9002956971651933814852) (lf 3422773267)) (node (lf 1098981675520925844) (lf 8264961083723387158552) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 16309182611) (lf 1564767) (lf 16309182611) (lf 16309182611)) (node (lf 136905775554793) (lf 9002857859474782650376) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330428900450345598984) (lf 878304192388087836) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107765) (lf 981896879422521372) (lf 8389107765) (lf 8389107765)) (node (lf 794719) (lf 747678908379611156) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 127553281785876) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597587) (lf 3309867) (lf 115461874925636) (lf 1597587)) (node (lf 270365) (lf 1008923975214694486) (lf 270365) (lf 270365)) (node (lf 13490512069) (lf 918844287360761910) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 860290895269298232) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 3424599) (lf 9002857885863061717048) (lf 13624270987)) (node (lf 32439284441139) (lf 113263388508176) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465358) (lf 9298276015816687157320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867061) (lf 129749620613212) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004465171) (lf 3506559) (lf 9003074071839315427408) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 1008918476918358040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 882780300131205128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 945830694713180168) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 107214463729710) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 9150593952646429409308) (lf 1564855) (lf 1564855)) (node (lf 1153045214564843680) (lf 81370236551188) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1056893) (lf 8560181044298291658772) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1105927) (lf 3391803) (lf 129755928952906) (lf 1105927)) (node (lf 1400995) (lf 16644333688) (lf 1400995) (lf 1400995)) (node (lf 14027399305) (lf 9150593966940080570422) (lf 14027399305) (lf 14027399305)) (node (lf 15906726059) (lf 105015977672764) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246853) (lf 3408225) (lf 1062950674377703480) (lf 10537246853)) (node (lf 8929061901273753084066) (lf 1135024762163740688) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092016033906830) (lf 1117015866581385312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 93467615510536) (lf 16712114405) (lf 16712114405))) (node (node (lf 99516071190661) (lf 113262784528400) (lf 99516071190661) (lf 99516071190661)) (node (lf 136901614297269) (lf 9150593950447406153752) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843353) (lf 1062972116733624328) (lf 1843353) (lf 1843353)) (node (lf 70926889558109) (lf 107761535320076) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 33537051025429) (lf 13087703092) (lf 33537051025429) (lf 33537051025429)) (node (lf 1459221259681833026) (lf 13422362670) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1990887) (lf 12617244732) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 127554489745446) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 134156257230956) (lf 13355901063)) (node (lf 15637880999) (lf 837755296490422288) (lf 15637880999) (lf 15637880999)) (node (lf 129207314800843) (lf 8265123232001670463546) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726093) (lf 945864779774967878) (lf 15906726093) (lf 15906726093))) (node (node (lf 9346855575561) (lf 3342697) (lf 8560226102284798001212) (lf 9346855575561)) (node (lf 11363716799950966136882) (lf 810731499300438040) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123159329751244) (lf 9298276019115222040654) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130743) (lf 7674611221371986198536) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893319) (lf 112161126023192) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 9150404801462079504412) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407790235) (lf 909804096918732812) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975724) (lf 8560136003903971360780) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 720662262378037388) (lf 1008908582051905594) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687883271) (lf 918834391621746740) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443580645) (lf 14966997074) (lf 16443580645) (lf 16443580645)) (node (lf 3293453) (lf 103366038880306) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 107764756545596) (lf 1138821)) (node (lf 1269911) (lf 123158994116704) (lf 1269911) (lf 1269911)) (node (lf 57729259987013) (lf 1135019268364009524) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1044926379995160614) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812045835) (lf 3490127) (lf 8560226092389193351210) (lf 1812045835)) (node (lf 1941693) (lf 900822184887795728) (lf 1941693) (lf 1941693)) (node (lf 8707800064226900869260) (lf 8265105225299742343240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 1044949469739343952) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 3506553) (lf 8560226107782356140102) (lf 10403094675)) (node (lf 65424633258023) (lf 7600896311467144855576) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728661) (lf 666607518017028104) (lf 1728661) (lf 1728661)) (node (lf 141303956283625) (lf 8707745983091911983112) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893321) (lf 112163273539612) (lf 10268893321) (lf 10268893321)) (node (lf 12685107381) (lf 1135019266753396764) (lf 12685107381) (lf 12685107381)) (node (lf 1843423) (lf 860288693830090772) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 801722103706828820) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 134153572876356) (lf 1409359877)) (node (lf 6509830169) (lf 1117010368419266646) (lf 6509830169) (lf 6509830169)) (node (lf 128107132035271) (lf 9150485880549023481910) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 1004413779926663224) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 8707746009480191049784) (lf 7453250302387237781643)) (node (lf 92487031319406406267060242) (lf 1671184) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405666967755) (lf 1117005970976735310) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724918087124272316468) (lf 76974940848136) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836929063844724740) (lf 89620398407696) (lf 1062977062656868444) (lf 10182836929063844724740)) (node (lf 3825655861) (lf 8043708241229526974488) (lf 3825655861) (lf 3825655861)) (node (lf 14430036119) (lf 909832137216704520) (lf 14430036119) (lf 14430036119)) (node (lf 16980599019) (lf 8707908112678497615880) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 113262784528430) (lf 6107389979) (lf 6107389979)) (node (lf 175930450870304) (lf 9298275991627431346204) (lf 175930450870304) (lf 175930450870304)) (node (lf 827459) (lf 1099000914557960212) (lf 827459) (lf 827459)) (node (lf 17249050873) (lf 945837291782946836) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617368583) (lf 3309885) (lf 127557308317776) (lf 2617368583)) (node (lf 56628003266567) (lf 1135043458626453624) (lf 56628003266567) (lf 56628003266567)) (node (lf 1663051) (lf 918844287629197370) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 891820484734795844) (lf 16846250155) (lf 16846250155))) (node (node (lf 918820095354028164) (lf 3514795) (lf 9003074058645175894072) (lf 918820095354028164)) (node (lf 1482805) (lf 16643981328) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 8265105228598277226574) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664461493) (lf 107761266884616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312389) (lf 123156241842192) (lf 10537312389) (lf 10537312389)) (node (lf 16711622837) (lf 810733698323693596) (lf 16711622837) (lf 16711622837)) (node (lf 16711950537) (lf 1004384090159480844) (lf 16711950537) (lf 16711950537)) (node (lf 68727329235005) (lf 115458116829196) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 963877534855512118) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 136353133035566) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925283) (lf 14966882372) (lf 1925283) (lf 1925283)) (node (lf 3457287) (lf 101166478721066) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13745036271623) (lf 3162439) (lf 9002857875967457067046) (lf 13745036271623)) (node (lf 1908873) (lf 10469212176) (lf 1908873) (lf 1908873)) (node (lf 8043708269824413548682) (lf 136351925076026) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484301) (lf 122608834805830) (lf 16980484301) (lf 16980484301))) (node (node (lf 44531361882121) (lf 3244397) (lf 1098981670956793916) (lf 44531361882121)) (node (lf 134702591025331) (lf 10200924184) (lf 134702591025331) (lf 134702591025331)) (node (lf 63228026216531) (lf 9298140915524447191126) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 6936804508817045258248) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1008895936929988632) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 8264979100320919928860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331803290) (lf 945832893937762316) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1139548161054703804) (lf 1044912086343974924) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 846764701413179532) (lf 1116999922454822970) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 98531217821732469624815622) (lf 9297978767246163886132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 15570821224) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 114361155321906) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 115461338054716) (lf 1138823)) (node (lf 1237135) (lf 963883583041880142) (lf 1237135) (lf 1237135)) (node (lf 57729259986953) (lf 8265123228703135580212) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621361843598311524) (lf 846770194809847850) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 2885902347) (lf 3260753) (lf 9002893911361545863218) (lf 2885902347)) (node (lf 25841409253391) (lf 1135009369000722448) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 119860189937736) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1044950575089516626) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 3375485) (lf 9002947967751213940810) (lf 14161207443)) (node (lf 101717107957927) (lf 7600959361861928157208) (lf 101717107957927) (lf 101717107957927)) (node (lf 2007237) (lf 14966390792) (lf 2007237) (lf 2007237)) (node (lf 17249018089) (lf 7748524298456525225992) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268876937) (lf 981874339434151964) (lf 10268876937) (lf 10268876937)) (node (lf 16980091067) (lf 8043744272225569259548) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 891817739512496148) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 7305757411287486660628) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 13288308806) (lf 4630683653)) (node (lf 10805813401) (lf 14631329882) (lf 10805813401) (lf 10805813401)) (node (lf 128106595147913) (lf 1008918478931623990) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 1004418177973239864) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887580933094851559428) (lf 3539291) (lf 8560181064089500958776) (lf 9887580933094851559428)) (node (lf 102816485367955) (lf 981897974504865808) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967695) (lf 14362968150) (lf 131405666967695) (lf 131405666967695)) (node (lf 16712114419) (lf 81372987424776) (lf 16712114419) (lf 16712114419))) (node (node (lf 99516071190675) (lf 98966985670672) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639543) (lf 9298086838244058185752) (lf 8120639543) (lf 8120639543)) (node (lf 1761481) (lf 1004417075240370184) (lf 1761481) (lf 1761481)) (node (lf 16846315707) (lf 7231790286609372577804) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 1335342) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 1008905279020367918) (lf 581699) (lf 581699)) (node (lf 876579) (lf 12819185706) (lf 876579) (lf 876579)) (node (lf 3162371) (lf 101166210285606) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79187223900077411688054791) (lf 3408193) (lf 127557442535506) (lf 79187223900077411688054791)) (node (lf 15503646887) (lf 900803493189845008) (lf 15503646887) (lf 15503646887)) (node (lf 12175328519691862294538) (lf 9150485882748046737466) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639378441399517284) (lf 107758515617860) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 3154239499) (lf 3228003) (lf 7748515319844572790844) (lf 3154239499)) (node (lf 33538661834773) (lf 6862891440528599253016) (lf 33538661834773) (lf 33538661834773)) (node (lf 1513254010252492816) (lf 8265123242996786741326) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2023543) (lf 115457848393736) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 136350381572112) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 6862999529118679597084) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 860280996711710732) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 134149814779916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 1116992774085738550) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369576645) (lf 1008926169741606958) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 13557555274) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 111062083518506) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760533807327459983364) (lf 3293511) (lf 8707755006783841157158) (lf 79791760533807327459983364)) (node (lf 10994736874783047434250) (lf 136347495284752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912724082885) (lf 963882483865796680) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 1004417079669555274) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389081661512728588) (lf 3211631) (lf 7674737355146901635140) (lf 10035389081661512728588)) (node (lf 103916265447573) (lf 918833290231054360) (lf 103916265447573) (lf 103916265447573)) (node (lf 12470404365078690807826) (lf 123159932829786) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440393833) (lf 828737104401334280) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 1116982327987077144) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 918844285615931420) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1044940126306500620) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 101165002326036) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 963880284506996808) (lf 221207) (lf 221207)) (node (lf 113812943986823) (lf 102266661453876) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 15838576735) (lf 7047274567) (lf 7047274567)) (node (lf 3227925) (lf 129754318340146) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 111063023042616) (lf 155653)) (node (lf 778255) (lf 13422362691) (lf 778255) (lf 778255)) (node (lf 8486466157489772093634) (lf 8265042163909842763828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577798375) (lf 1004403883113906214) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004103) (lf 3244363) (lf 7305793452179133595690) (lf 13490004103)) (node (lf 1053944578863022218) (lf 1008905279020367888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871693) (lf 1135019269706186824) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877774) (lf 1062972121162809418) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1812111379) (lf 3228021) (lf 936856480807256132) (lf 1812111379)) (node (lf 1098981675520925874) (lf 7379517368183718068248) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430134419) (lf 138553498501216) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 7674692286165279014920) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330320810210796666888) (lf 878300893853155356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860085) (lf 9150485866255372320796) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846287716380) (lf 12819005460) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 14093889000144529899614) (lf 114359142055956) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1335435) (lf 3162411) (lf 108864805060676) (lf 1335435)) (node (lf 1318945) (lf 13826023502) (lf 1318945) (lf 1318945)) (node (lf 12101424440460528091144) (lf 138550545711156) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 136904835915977) (lf 1004413779524010034) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476770955) (lf 3293523) (lf 846777891189915704) (lf 11476770955)) (node (lf 1360147563759845390) (lf 13422362640) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 43435743043599) (lf 9298167929425630068808) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224480056519836713138) (lf 1099000918718709842) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 3359103) (lf 1098992666073071696) (lf 1220629)) (node (lf 135801968418983) (lf 927853683625541656) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 1004403881100640264) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 7748569334452799012872) (lf 8389615731) (lf 8389615731))) (node (node (lf 6789122479188201341064) (lf 13087506460) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16980091037) (lf 119857237147676) (lf 16980091037) (lf 16980091037)) (node (lf 17248821457) (lf 1004417076045676564) (lf 17248821457) (lf 17248821457)) (node (lf 2105473) (lf 8560136008302017871892) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 115462277578826) (lf 13221601413)) (node (lf 352291) (lf 1117015863829921888) (lf 352291) (lf 352291)) (node (lf 13490495625) (lf 8043744286519220420662) (lf 13490495625) (lf 13490495625)) (node (lf 16040960235) (lf 882808887433527356) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246859) (lf 3342685) (lf 8560226100085774745656) (lf 10537246859)) (node (lf 133602945163411) (lf 981902372551442448) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191291231262545068174) (lf 1117012568046501978) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028069) (lf 666607517815701512) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321931657349) (lf 107214866432016) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120639513) (lf 119856968712216) (lf 8120639513) (lf 8120639513)) (node (lf 16711868617) (lf 1044940126038065160) (lf 16711868617) (lf 16711868617)) (node (lf 2072701) (lf 97865930522636) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 963877534721294388) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 1008908577555300398) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 12819300408) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 114360350015526) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 16375513180) (lf 11208351879)) (node (lf 1368201) (lf 1116976278524854288) (lf 1368201) (lf 1368201)) (node (lf 129207314784459) (lf 1135019268766662714) (lf 129207314784459) (lf 129207314784459)) (node (lf 200119438647396) (lf 1004413780866187334) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 13892706443) (lf 3211625) (lf 7674755365147364638780) (lf 13892706443)) (node (lf 64325255864341) (lf 85772107743256) (lf 64325255864341) (lf 64325255864341)) (node (lf 1008921229322191048) (lf 9298167932724164952142) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986667575) (lf 6936723444023752441864) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659591) (lf 819744752580083736) (lf 5838659591) (lf 5838659591)) (node (lf 103916399648939) (lf 98966515908636) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 891817738975625228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719037) (lf 7231970430594467725324) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638229) (lf 927843788759089210) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630279) (lf 16912449582) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 14966980688) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 129753781469226) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 127555697705016) (lf 155659)) (node (lf 1319055) (lf 117661435977814) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 981896881033134132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1004418176765280294) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490135177) (lf 3359055) (lf 9002893906963499352106) (lf 13490135177)) (node (lf 12684976269) (lf 12214255632) (lf 12684976269) (lf 12684976269)) (node (lf 130305886822541) (lf 113263120072776) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679219) (lf 114362027835472) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570256915) (lf 3375481) (lf 8707908145663846449220) (lf 5570256915)) (node (lf 1499191) (lf 100065759117336) (lf 1499191) (lf 1499191)) (node (lf 8929206034056095482002) (lf 860264503768612872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130805) (lf 7305793433487435923464) (lf 16712130805) (lf 16712130805))) (node (node (lf 10330428900450345582600) (lf 900805692213190684) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107741) (lf 1008918477186793500) (lf 8389107741) (lf 8389107741)) (node (lf 778331) (lf 1004396185324437524) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 129752305074196) (lf 2105567) (lf 2105567)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 13154091076) (lf 7158066364012550996100)) (node (lf 6509830173) (lf 1008923977362178134) (lf 6509830173) (lf 6509830173)) (node (lf 128106595147973) (lf 7600959378354602573878) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016101) (lf 1004410481391730744) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476885643) (lf 3473751) (lf 7305793459875714990136) (lf 11476885643)) (node (lf 92484965266054652776169490) (lf 117661435084816) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929432590) (lf 981897982155374670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306044981) (lf 134155384815708) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 29139004497941) (lf 3539327) (lf 1062964968028864594) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 13691453464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104422856248573974) (lf 1004410478170505224) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266907) (lf 8707809033486695284744) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107144219) (lf 107214597963822) (lf 6107144219) (lf 6107144219)) (node (lf 175925887434784) (lf 9298167905236374257692) (lf 175925887434784) (lf 175925887434784)) (node (lf 843877) (lf 1044916484390510612) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 8560199058696801173524) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 134153975529546) (lf 1006706695)) (node (lf 1466531) (lf 16644595832) (lf 1466531) (lf 1466531)) (node (lf 128107132035209) (lf 9298167919530025418806) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1044940129527726140) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 3440993) (lf 1098979471933538360) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 1008926169741606928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 1135030265090900064) (lf 1712209) (lf 1712209)) (node (lf 136905641205941) (lf 97865662087176) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268876933) (lf 117660831105040) (lf 10268876933) (lf 10268876933)) (node (lf 12416639129) (lf 9298167903037351002136) (lf 12416639129) (lf 12416639129)) (node (lf 2040009) (lf 1099000913752653832) (lf 2040009) (lf 2040009)) (node (lf 70926889361469) (lf 108861046964236) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 18143888187405) (lf 1135006073083625524) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459205866317692932) (lf 1117002666804314158) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1892547) (lf 14966816828) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 129753513033766) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 6936804525309719674918) (lf 13356032135)) (node (lf 15637733513) (lf 900805692213133328) (lf 15637733513) (lf 15637733513)) (node (lf 120410416439435) (lf 119859250413626) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104127590605) (lf 1004418178912763974) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898509) (lf 3506539) (lf 8707800054874742849596) (lf 44531361898509)) (node (lf 11363716799950966136852) (lf 819738698689396760) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 123159329751240) (lf 8265123247394833252438) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577880279) (lf 765686709618032648) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 112163273506840) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 9297978754052024352796) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126021967331868874) (lf 936853735249412108) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445872513900345131196) (lf 936825694481678348) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 846764701413228692) (lf 1008913531397734458) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98531217821735768226848834) (lf 8264961099116549947444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 1564764) (lf 15638241477) (lf 15638241477)) (node (lf 3326221) (lf 107764085456946) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 108864268189756) (lf 1204357)) (node (lf 1269903) (lf 1671331) (lf 1269903) (lf 1269903)) (node (lf 40136939708425) (lf 8265069185507607035956) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1062940778773078054) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3178833) (lf 9002947950159027896362) (lf 2885787659)) (node (lf 1941645) (lf 112162668757008) (lf 1941645) (lf 1941645)) (node (lf 1062963875027697804) (lf 117661166649416) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16846332147) (lf 1062972121565462608) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 3539321) (lf 8707809067571555745862) (lf 12013707411)) (node (lf 65424633159703) (lf 102264782405656) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443400389) (lf 1004384089891045384) (lf 16443400389) (lf 16443400389)) (node (lf 17249018101) (lf 9002893888271801679880) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416393367) (lf 927831143905607708) (lf 12416393367) (lf 12416393367)) (node (lf 103916399665309) (lf 8043708243428550230044) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827035) (lf 1004403881905946644) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 6936804515414115024916) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 111063962566726) (lf 4630585349)) (node (lf 270353) (lf 1135024766928781398) (lf 270353) (lf 270353)) (node (lf 114912455614601) (lf 927853685638807606) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 1004417078461595704) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3391835) (lf 9002893914660080746552) (lf 1155085)) (node (lf 102816619602099) (lf 136353133035536) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858300559) (lf 1135020369486250062) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936101522781798452) (lf 6936606350433440595976) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836931262867980292) (lf 89620666875920) (lf 1099005860212703324) (lf 10182836931262867980292)) (node (lf 31339772813337) (lf 8265069170114444247064) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116066455) (lf 1004413776705437704) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 9003056017858387312648) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 119859854393390) (lf 10537361555) (lf 10537361555)) (node (lf 175930450837536) (lf 837768490630152238) (lf 175930450837536) (lf 175930450837536)) (node (lf 876647) (lf 12819152934) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 1044916484390486036) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764852231) (lf 3326269) (lf 129756331606096) (lf 4764852231)) (node (lf 10847144912192639614982) (lf 702645106632753168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328519692063694914) (lf 8043681238323460374586) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15772246187) (lf 909834883244310596) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3539297) (lf 7305793462074738245692) (lf 1171471)) (node (lf 33538930286643) (lf 16912449552) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750363153) (lf 117661569302606) (lf 53331750363153) (lf 53331750363153)) (node (lf 16980549813) (lf 108860778528776) (lf 16980549813) (lf 16980549813))) (node (node (lf 12147990677) (lf 123158389325840) (lf 12147990677) (lf 12147990677)) (node (lf 16711622809) (lf 10469359644) (lf 16711622809) (lf 16711622809)) (node (lf 16711950489) (lf 12818939916) (lf 16711950489) (lf 16711950489)) (node (lf 68726792364093) (lf 9395994636) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569877) (lf 1008913531129298998) (lf 51131384569877) (lf 51131384569877)) (node (lf 13758963909) (lf 13825065006) (lf 13758963909) (lf 13758963909)) (node (lf 1990851) (lf 13289119814) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 103365502009386) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209157) (lf 3211591) (lf 7305793449980110340134) (lf 40133852209157)) (node (lf 127555698213000) (lf 1134992876326060048) (lf 127555698213000) (lf 127555698213000)) (node (lf 8634004080183119200394) (lf 138550948364346) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135037413930598604) (lf 1044943972181205062) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10035172900632860393480) (lf 3260781) (lf 8707908141265799938108) (lf 10035172900632860393480)) (node (lf 103915996995733) (lf 1116976278525034520) (lf 103915996995733) (lf 103915996995733)) (node (lf 50033618214931) (lf 123159664394326) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 7231952413996934955016) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 1008913529116033048) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 102265050841116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 1004418175020449804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609204256956) (lf 91269397528596) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 270359) (lf 1135014320964337722) (lf 270359) (lf 270359)) (node (lf 98531217821735768159698950) (lf 7379535397975390371892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008067021611204) (lf 15570108511) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3490065) (lf 115460666966066) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 12617220156) (lf 1204359)) (node (lf 1564823) (lf 981897981551394894) (lf 1564823) (lf 1564823)) (node (lf 57729796874309) (lf 119858847760436) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 1004418177033715754) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5033517067) (lf 3162451) (lf 7231970454783723536440) (lf 5033517067)) (node (lf 61026049810471) (lf 112163608395792) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139655) (lf 9150566955237920948296) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 1044950569250971730) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 3391869) (lf 8560235120479169036368) (lf 12013756563)) (node (lf 101717107957911) (lf 8043681219631762702360) (lf 101717107957911) (lf 101717107957911)) (node (lf 1613973) (lf 747672311309844488) (lf 1613973) (lf 1613973)) (node (lf 17249018041) (lf 891787499184635912) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393365) (lf 981891931620196380) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021021) (lf 8265105201110486532124) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555735073) (lf 891794096455729172) (lf 53332555735073) (lf 53332555735073)) (node (lf 2023615) (lf 7453331363877431509012) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9463472261) (lf 3375413) (lf 127556637229126) (lf 9463472261)) (node (lf 15100813469) (lf 1117012567442522202) (lf 15100813469) (lf 15100813469)) (node (lf 14027399365) (lf 13691699254) (lf 14027399365) (lf 14027399365)) (node (lf 7449960523) (lf 1044940129259290680) (lf 7449960523) (lf 7449960523))) (node (node (lf 1206973497100812292) (lf 3178845) (lf 9002902921859335503928) (lf 1206973497100812292)) (node (lf 133603213615283) (lf 1008919572671741968) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717255) (lf 1117010369023246422) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641320629) (lf 6789068426640514777096) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10268876947) (lf 107214463729680) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 8043744270026546003992) (lf 66524279136281) (lf 66524279136281)) (node (lf 2040023) (lf 945830694914506760) (lf 2040023) (lf 2040023)) (node (lf 16846250203) (lf 7674512144379207122956) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 548910) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 12080021550) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 11409285162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 103365233573926) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 129756465823826) (lf 9597689991)) (node (lf 15503515783) (lf 112160386777104) (lf 15503515783) (lf 15503515783)) (node (lf 99740291233317385788735498) (lf 9298059835337991585850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639378441399517284) (lf 122608700588100) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301723147) (lf 3260771) (lf 882808887232200764) (lf 5301723147)) (node (lf 64325524299827) (lf 7379400274593406222360) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858317001) (lf 119860592590926) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147479) (lf 9127559176) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 136352529055760) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 7379508363183486566428) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398278219) (lf 765688908842614796) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 6936804511016068513804) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280076) (lf 1116999922186387510) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490495621) (lf 14630469678) (lf 13490495621) (lf 13490495621)) (node (lf 7315726437) (lf 13556768842) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 114360618450986) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 9002947947960004640806) (lf 9740205138888510980100)) (node (lf 10994736881380117200906) (lf 819754091852234768) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323595) (lf 981896882375311432) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449731119) (lf 945866978798223434) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512728584) (lf 3285391) (lf 8560181070686570725444) (lf 10035389081661512728584)) (node (lf 134702859493557) (lf 7600869289869380583448) (lf 134702859493557) (lf 134702859493557)) (node (lf 12470512451469747699730) (lf 9150593986731289870426) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 70926621122665) (lf 8560117987306438590472) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13745439023113) (lf 1116999920173121560) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124085) (lf 7896107269240841109532) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057693) (lf 1044912086343999500) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 103364025614356) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 981894683016511560) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 9297996781644673400884) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 15839518828) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 134152364916786) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 114361557975096) (lf 286725)) (node (lf 10551960966120767406094) (lf 13423370312) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7896134315035445444742) (lf 109963242962996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257863) (lf 1004413778718703654) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268778629) (lf 3260747) (lf 7674728333653995716650) (lf 10268778629)) (node (lf 1548459) (lf 12080021520) (lf 1548459) (lf 1548459)) (node (lf 130306155323589) (lf 7896134315027861192776) (lf 130306155323589) (lf 130306155323589)) (node (lf 1990771) (lf 1099000918181838922) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 3277173) (lf 8560226106682844512324) (lf 3422724115)) (node (lf 1098979476296319124) (lf 918834389742698520) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16309248211) (lf 9298276029010826690656) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259417144) (lf 846751502910849032) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345598996) (lf 878301993364799516) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860061) (lf 9298059818845317169180) (lf 68723570860061) (lf 68723570860061)) (node (lf 1567320846489067548) (lf 9932890132) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105595) (lf 115458653700116) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597579) (lf 3195179) (lf 111063828348996) (lf 1597579)) (node (lf 2214830105) (lf 1135020368882270286) (lf 2214830105) (lf 2214830105)) (node (lf 12101532530700077023240) (lf 918836590779252790) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16712016103) (lf 945860937054306354) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624254603) (lf 3342675) (lf 8560136028093227171896) (lf 13624254603)) (node (lf 11142328842320922066958) (lf 1117002666804314128) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 61028197523471) (lf 136352864600136) (lf 61028197523471) (lf 61028197523471)) (node (lf 2007157) (lf 127556167467100) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 3383707) (lf 8707908152260916215888) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 963882480644571160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 860290892048072712) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615723) (lf 936823495458422792) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 1116999920441557020) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913244) (lf 9298140883638609985564) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15101206689) (lf 945837291984273428) (lf 15101206689) (lf 15101206689)) (node (lf 8658067577) (lf 7305793440084505690132) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13556744266) (lf 13221666949)) (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846266603) (lf 891816086688284732) (lf 16846266603) (lf 16846266603))) (node (node (lf 112710479093899) (lf 3318163) (lf 9002947957855609290808) (lf 112710479093899)) (node (lf 133603213598867) (lf 14362001424) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092566125297806) (lf 1135026966556016730) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980582645) (lf 8559955857719852957704) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516339658901) (lf 109964249595920) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639157) (lf 9298140881439586730008) (lf 12416639157) (lf 12416639157)) (node (lf 1843401) (lf 1044909887320743944) (lf 1843401) (lf 1843401)) (node (lf 68727732084845) (lf 101164465455116) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 981891933230809140) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 12482723886) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 14966784056) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 115459861659686) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 129757942218856) (lf 13355835527)) (node (lf 1908903) (lf 1134990677302771728) (lf 1908903) (lf 1908903)) (node (lf 120410282221707) (lf 113262180548666) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127639757) (lf 1004417079401119814) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13892706439) (lf 3228009) (lf 7748569363040101335100) (lf 13892706439)) (node (lf 64325524299797) (lf 9150287705672744402968) (lf 64325524299797) (lf 64325524299797)) (node (lf 1008921229322191048) (lf 136353267253326) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130803) (lf 7231889363602151653384) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 878301993096364056) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 9297969746852769595420) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 891789698409218060) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 7674692288364302270476) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386137229) (lf 963877535123947578) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 6863008549512073887796) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 14094426194) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 134151828045866) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 129754720993336) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 119860459233370) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 1008918478797406260) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 91265841201190) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803497552822404) (lf 3440975) (lf 8560181056392919564330) (lf 900803497552822404)) (node (lf 15906349227) (lf 1116992771199516688) (lf 15906349227) (lf 15906349227)) (node (lf 1062963875027697860) (lf 9298086864632337252424) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8255332403) (lf 122609505894480) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 3424633) (lf 9003056050843736145988) (lf 5570453523)) (node (lf 31339772796967) (lf 9150404799263056248856) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728709) (lf 630578720997998600) (lf 1728709) (lf 1728709)) (node (lf 16712130793) (lf 7674728314962298044424) (lf 16712130793) (lf 16712130793))) (node (node (lf 84122774184073) (lf 900827138327379996) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570810909) (lf 13691486236) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 801722103908155412) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 134150351650836) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1089541) (lf 3440943) (lf 127556503011396) (lf 1089541)) (node (lf 2214797329) (lf 14362632278) (lf 2214797329) (lf 2214797329)) (node (lf 110514274869385) (lf 8265042165009354391606) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241481) (lf 891817741928415288) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624369291) (lf 3490135) (lf 7674728341350577111096) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 119860458373136) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644899552838074382) (lf 1008919579919646798) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936103172250681444) (lf 1062977062656868447) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182728842672787832836) (lf 1335363) (lf 8707908153360427843666) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 1117004867975446552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134471) (lf 891817738707189768) (lf 14430134471) (lf 14430134471)) (node (lf 8255135803) (lf 1062924286098636808) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644179) (lf 107214866432046) (lf 3959644179) (lf 3959644179)) (node (lf 175930450870328) (lf 136349911810076) (lf 175930450870328) (lf 175930450870328)) (node (lf 876645) (lf 1062930883168428052) (lf 876645) (lf 876645)) (node (lf 1056889) (lf 936830092528189460) (lf 1056889) (lf 1056889)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 115462680232016) (lf 2617319431)) (node (lf 1368103) (lf 16912769148) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 136351656640566) (lf 15638012041) (lf 15638012041)) (node (lf 16040943787) (lf 1098983325056270396) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758472325) (lf 3473761) (lf 8707908139066776682552) (lf 13758472325)) (node (lf 8929061900174174208146) (lf 15033171984) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412361) (lf 16644669560) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114357) (lf 101164197019656) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147957909) (lf 119857706909712) (lf 12147957909) (lf 12147957909)) (node (lf 16711622839) (lf 136349643374616) (lf 16711622839) (lf 16711622839)) (node (lf 1646745) (lf 860268902083624972) (lf 1646745) (lf 1646745)) (node (lf 68727329366109) (lf 111060070252556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129505521677) (lf 837769597188259894) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940559313576148996) (lf 117661435084846) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 13154902084) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 134151559610406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 7231970444888118886438) (lf 7305658333200028598407)) (node (lf 1515657) (lf 112160655245328) (lf 1515657) (lf 1515657)) (node (lf 129206509461643) (lf 123157785346106) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484325) (lf 108864469696582) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361898505) (lf 3178861) (lf 9002947960054632546364) (lf 44531361898505)) (node (lf 103916265447603) (lf 900803493190025240) (lf 103916265447603) (lf 103916265447603)) (node (lf 123159329734856) (lf 119861129461846) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880247) (lf 8560054936911655288840) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 927848735823216664) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 7379535384781250838556) (lf 138001260109979) (lf 138001260109979)) (node (lf 999919527894007962) (lf 1004417075508805644) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153060609606975676) (lf 8560226075896518934540) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 846764701413228684) (lf 12483584058) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98530627489893313900199942) (lf 100067638165556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 778332) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 108863597101106) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 111063291478076) (lf 1335429)) (node (lf 1564827) (lf 136353133650040) (lf 1564827) (lf 1564827)) (node (lf 57729796874311) (lf 113261777895476) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1099000915765919782) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3211601) (lf 7231970451485188653106) (lf 5033271307)) (node (lf 15906349197) (lf 963872580610506768) (lf 15906349197) (lf 15906349197)) (node (lf 1062962225558880396) (lf 9298122893429356281928) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662547) (lf 1099000918584492112) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 3187075) (lf 1044943972181180486) (lf 14161191059)) (node (lf 11437512781245968695318) (lf 9297996766251510611992) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14161584277) (lf 12818907144) (lf 14161584277) (lf 14161584277)) (node (lf 16712114409) (lf 7453376393276635529224) (lf 16712114409) (lf 16712114409))) (node (node (lf 88520954912905) (lf 927848736091652124) (lf 88520954912905) (lf 88520954912905)) (node (lf 139100906021045) (lf 113260167282716) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827031) (lf 1004406080929234964) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 7674674278363839266836) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 114362497499206) (lf 1409392645)) (node (lf 6509830161) (lf 1008926176385433690) (lf 6509830161) (lf 6509830161)) (node (lf 15638012103) (lf 963882482657837110) (lf 15638012103) (lf 15638012103)) (node (lf 7449976939) (lf 945860937456959544) (lf 7449976939) (lf 7449976939))) (node (node (lf 15944059559947) (lf 3440987) (lf 7674737348549831868472) (lf 15944059559947)) (node (lf 100617462112403) (lf 138552156323856) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405666967751) (lf 981902380201885782) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724936103172250566708) (lf 7674476113383164837896) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931263069331460) (lf 107212852920336) (lf 9003074085033454960744) (lf 10182836931263069331460)) (node (lf 66524279136309) (lf 113259898847256) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 936853734980976648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 81373255860236) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 123158389325870) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 900818886352863278) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 11140849702) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 1062930883168403476) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 134154378182736) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 810731499300257808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 8265042167208377647162) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224444023324234301610) (lf 945863680263340100) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154255887) (lf 3162467) (lf 7453367414664683094076) (lf 3154255887)) (node (lf 31339638579221) (lf 6641530511643681980440) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513262256791076936) (lf 9150548944137946316878) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16443547829) (lf 111059801817096) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925125) (lf 1335312) (lf 12147925125) (lf 12147925125)) (node (lf 1116994424628740248) (lf 1116978477548290076) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16711753881) (lf 9396019212) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658419772) (lf 127552744914956) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 12215148598) (lf 51131384569869) (lf 51131384569869)) (node (lf 125907840344261) (lf 1117005965339246638) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 13288333382) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 107763548586026) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 7674737338654227218470) (lf 40133852274697)) (node (lf 1400875) (lf 123151745138704) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 9298276008120105762874) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 1062958370959122502) (lf 1957999) (lf 1957999))) (node (node (lf 82209907356971112272592904) (lf 3309933) (lf 9003056046445689634876) (lf 82209907356971112272592904)) (node (lf 134702859460787) (lf 6715425574329711493144) (lf 134702859460787) (lf 134702859460787)) (node (lf 63227757748243) (lf 136353804124246) (lf 63227757748243) (lf 63227757748243)) (node (lf 9150697582724241866934) (lf 7305739390291907379208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 10939990040) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 9150422815860589019164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057755) (lf 105012756447244) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 93468420816916) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 112163609403464) (lf 270351) (lf 270351)) (node (lf 118211393167559) (lf 918836590645035060) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 15571083368) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 11946131506) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 127555966140476) (lf 1335431)) (node (lf 1826967) (lf 1008919577168183374) (lf 1826967) (lf 1826967)) (node (lf 44535120437257) (lf 123157382692916) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196222757368004680) (lf 1062942977796333610) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 80396297311661228071944203) (lf 3195219) (lf 7305757431078695960632) (lf 80396297311661228071944203)) (node (lf 61026049777679) (lf 963880277192015888) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 9298140907827865796680) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846315731) (lf 1062964968028889170) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 3416479) (lf 9002956978249003581520) (lf 14161240211)) (node (lf 135802102669491) (lf 109961363914776) (lf 135802102669491) (lf 135802102669491)) (node (lf 2007189) (lf 860280996443275272) (lf 2007189) (lf 2007189)) (node (lf 16712016057) (lf 8560181037701221892104) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805780617) (lf 1008895937198424092) (lf 10805780617) (lf 10805780617)) (node (lf 12685058205) (lf 117658213859356) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450695200) (lf 1004411578487455764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 7674692292762348781588) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 129755660517446) (lf 10000343173)) (node (lf 15100813465) (lf 1135026965952036954) (lf 15100813465) (lf 15100813465)) (node (lf 128107132035269) (lf 1117004869988712502) (lf 128107132035269) (lf 128107132035269)) (node (lf 8255266891) (lf 1062972119954849848) (lf 8255266891) (lf 8255266891))) (node (node (lf 1206980094371930122) (lf 3244381) (lf 7674755362948341383224) (lf 1206980094371930122)) (node (lf 133602810945683) (lf 13825064976) (lf 133602810945683) (lf 133602810945683)) (node (lf 113813078204559) (lf 1135024767532761174) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 6936642379230459625480) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626131) (lf 100066497314832) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 117657945423896) (lf 3825639449) (lf 3825639449)) (node (lf 1761433) (lf 1004418174752014344) (lf 1761433) (lf 1761433)) (node (lf 16846250171) (lf 8559955859918876213260) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 136352529055790) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 1135006070465789998) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 14966669354) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 107763280150566) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 134154512400466) (lf 10134560903)) (node (lf 127005875298439) (lf 963853888912556048) (lf 127005875298439) (lf 127005875298439)) (node (lf 120410416455883) (lf 963882482926272570) (lf 120410416455883) (lf 120410416455883)) (node (lf 200118431989860) (lf 1044942872669577284) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 3154239495) (lf 3309923) (lf 8560172059089269456956) (lf 3154239495)) (node (lf 64324987412501) (lf 7600761203478323494936) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573325) (lf 9298140911126400680014) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 127552476479496) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 138551552344080) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 918833290499489820) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278171) (lf 860285394758287372) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245757) (lf 7231952416195958210572) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86322065875085) (lf 1135014320695902262) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609413) (lf 15033172014) (lf 15369609413) (lf 15369609413)) (node (lf 7852597349) (lf 14966931530) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 115460130095146) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740205143286557491204) (lf 3424585) (lf 6936804527508742930474) (lf 9740205143286557491204)) (node (lf 12550758539) (lf 900818886352863248) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 1008918480139583560) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 1004418179181199434) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10035389081661512712200) (lf 3482023) (lf 8707755023276515573828) (lf 10035389081661512712200)) (node (lf 134702591025301) (lf 8264952076524132401176) (lf 134702591025301) (lf 134702591025301)) (node (lf 12470512453668770955282) (lf 138553095848026) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 9002839845076273135624) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759301653) (lf 1135014318682636312) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094124061) (lf 8043681221830785957916) (lf 4094124061) (lf 4094124061)) (node (lf 1567320846489067610) (lf 1062954524816015372) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1007711) (lf 107762072190996) (lf 1007711) (lf 1007711))) (node (node (lf 778267) (lf 1008916280780783688) (lf 778267) (lf 778267)) (node (lf 118211393151111) (lf 918844287226544180) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 16376127604) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 103366441533496) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p39625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ca8fdc6a323f5477e1e291dea3530ee48d451a7849a469a8f1c3c523c5472e1dd91caa3a30f048e8519f8782467a8eec59523b9464e1d491928997166426543e387820f8a2b6c5950ad911e61e2847888e70f142394471878a11c28adc24d22b513162cc84c48987166426144c98b321322194c3ab06510cb61d5832c865f0eac197437987520de21b9c3a906e50dc61d4837084c3092413042c9849a0b22166c24d059914361e3850c88170f0c20545378b2e14da193c3ab064d0cae1d5832a85a3093416842cb849a0b2a167c24d059d0a161258284881b0f0c206440987861022202c3c30809101e1e1840688eb0f1423a4477878a11da2bac5950ae915c62ca85708adf16542b745738b2a15ca8a8c3c522a116ae2c985aaa4930f0c92441f3849a07ca8d5c3ab235545ae022916aa4d317ac36c5267820e0abc9018134a4cb061c931c8cd100b2444402526180760f4292fc13524bb48341e8525b821248ea92cc5cb0db1495e42388af91a622ba422c9111089495692886b2a4a71acc1e8925190de2422927c107247549363ff8908a497070c332524980da184c2065247849a1cdc39882d087a30ee41e852458b161ec42cf480f90ca203a91bc239246d490e39b83728b47162c2d15241875605b4193523f8e023b16466890f9222243a75fcebf1d733ae40ea81d71d613ae676281d11d713afe75f8eb503a63c1a91ec7890f221daa91dc3b9007604cc90683d0a47306dc06281e8a46f162c3d8859f23ae0eca1bac3a906e948d61048213034948ce918823b042607b2308c6110c1a1e8a157c247055d48c611d81a4a45f1cdc1ba522d8c7609148dd522b8bf6014430f807f0fbb23a446387dca453035c152437787520dda913c3a90e6e0dda912c1b903dd488e3d386ab0eb148862f0861ea43f091404a827ca43b10842f083d097e302543e54b0388ee11e4259849895ef2c3c57b8339068a2fc257bcb0f16060cec57b521b998633442bb8cc8a4330ea434a869906f11f2e1de86410f96484a90bc03907a548561d486950d320dca909c245013a09f21e9c5e507a51ef62f2863b0772091404a80390f7921be463886e8fff231c3ff52118bde1da436c520f8772074c8d491cd241b21c4400c8571001482e11e87950f0e137c2d552098b92172c3a152078bd218248f352058f560ec23bac0d1018a1dd4032802c879f0ee42f283cea38302548e051bd8bc646f2901c8330fed48068f387b30f4520ce48b8832a3ff40c42f19032a3fb176435c8674a3f70484286407b806a0f3c03d91f98fae21a28fbc035079d47d60169163058a0caa8f9c0a708e547c60dd81b708e547be42c882d924e20b28f6c58b0b4207648f5c8cb23d3247c40551e78e661cc42ec51e58c9a1a128f1c0a708e9478639a8770a3bf029c23b51dd8e72141c2b851db874a1dca8ecc58b047247542d091d790c2234646988d0a3ab08e41da51d38e5e06cc1b051d1808e0f8a8e7c6c70edd07ce3518121059907c60f8820903e546ee2de91bb0cc5473616f81070269472e300805907e51f5e48c87d6a39300f406951c790ce0f428e2c187238722a44938802a38300c407980bca37f21cc43343cb87720f2a8dec7510cc546ee477891711ad46e63a786b4a36f18e432f51b587720f4a8d9c63b0cbd46c61e791af8cc646b643588f3921623ca412c7510d691f1e3e389070d691ef613e88250f7a219c1e951ab8dea05dc19548819102245c43351a98bce00ec1e951a78d421d0416751a5821204d28d1c22d040e167c4088927119146861df868b021213fa3fec8fd0ff91c4e44089170fc51c2e38587130f45467e02283e2a33b074c061519b831646663839197900e234c48946658e6a15c2330c70f0e361e8a2d7c6650b5e19828cac6390cc5464e39f8372a313176434286950f45208e0038005104504460898111044544f630f881ba312206a3bac1df03c60314111811122791dce3b987870ee944f612480d3005a077c0f1913ca2af093417c915690471a3415744c78b32131a3e7c7cf10454646410887b918e21ea8c7c74f1ea9463648b888090e71ef4439518b90e6462648b88e2a30f12342449054a30b18ec31c8fdaa307245c41251818e9e198a8bfc7550cc545f643a8882a2eb18ec8ba48a38f8e228a8bdc5fb07e1239630f87c18f8223928b5c5ed22d521d63e08874a2f30a247ee5177910a242c450481d903a246441a517591de198a3e5c4590f9620aa8b9c66322e3220448b88eea2df246440e516d852240628b5c3c1087e12241f148898522404a3e5c7cb1111209e40e8919104d45a67a585ed1ead459e48b881a906f20dc414c90b1051459646787f391fe1fca0b8c17102ea00b28b1c17302de00b20b4c16b02d200b28b0c735037615c28afc0d701f9457642489271235456e178811505992c3e1a08333067e2c3a8acc40b09ba10328abc1150d320b328aac20b042607ba8a9c1b905860dc28a8c1b7037611da8a7c5df0dfe1aba8a6c20d042a07ba8a5c31b06ad451612485cb058609828a1d141228a450a8a4d00720320b547f95145a28a408a8a0d14105c60b547fe51478f1e1e1c0dc8374a28b0b647f551439ffe450680882dd1fd144fe19f834112f944f60348222879b0ee41e6513ba27644f40188f36a27b3aec89dc033006e3aca89cc2390761) (ReplayFast.packedGroup 6 0x13341d29304a6b708f4912529b90b20ed2939c3d50e6a117c94192730ada123c10a85070cce4a6c262535982ce1b941038847062d4d5e09e814d00594d5611b92b701f94d4e2c5815f238f471c2d15347a68e06fc16453518bde1b629a7c04f04a94d3603b818aa68f07cc9a382caa69704b411381daa6931ca43ad5325a64a076a9a3c6a10ae14d163c891a706554d0e01f808e91232244467534181a20e64912533f836a05040f5533d81a207a299dc1150591473e2cf91cf0eb12f5e06c80d717ad4ce62868522a66f0f1c1e2856ea66b06e40f65333840203f2998c6e5062d4cbe047932d803a0562963c45f2655223e963888ea6571e1c3c58573265308542635327901e0772992c80d109d4a8e0d5872b25460772991c8050fa54c8602785fd1025202e2be880aa63f21243e8836102b60aa4195531d842a15ca98dc0bd0dc71fb4438412b82561b8a98cc8850f854c5e30f93158f8221a2989c0d124494ac695883b4a62300fc8dc802ca61f2014986c85d07694c2e307840aa5071cd49415309837607ba983c7b50b554c1633981f10ee6148424c530387664c060ee92ff901a218297ec0d901f54bee3da9290a59f06ac96752f9836a06dc01652cf870e4b3a97bc15d03154bd60dc9226a5e706d40a081eca4c7168c931818ca5e31e243c88770a5df198c976c7ed11f14bae1428298a5d31bb43d152e78cfa12aa972c69d0f454b8e33e82a2a5c31a3440b52dfa4da125a96ec03901814b6e031808ea5b31cfc1bb5293871a4a4a33dc3870cf54b5e06b80faa5ab15f43d485a0a5a71cdc3da8770a5a306ac967c72b06c54b363d592cb87661d6c964c8e110b504e60a2813900594b1e455852ca58b01dc07e526f847249ba961c23700ee4b062d1926303150336066815303d54afe3e088f0a57b218495dc8d10b454ae610a8664a56f45942d152b584360692959c3b12563483c0c552afa2c60cb2956c0e309594aae3a085748dc706a40ed467b8e5606ac2be87a9045a162c46488cb109247a4470836306c2076c0ee875b0eb2456404a863b0d1a041c32f88ef230620cc40b827b055e1b8c33d88d8a55305b419552a581ae4a92953c04301a54a961d9927901f54a8e3ad880f901e248a950c1b30ac94a7e1ea8492a53b05b4196529b87f2176294cc45f0add4a5e93c83b2a52b057c0c552938f560eca948c23d0b554a3e30384c2a51b06ec2b9528b8a0215b2944c61308154a1e1ea922aa50b06b42bd87290ac94a0e22f8572a50308ec0a481eaa4ff118c059527d838a1d042b9527b87aa126293cc7f510c149de2cb850122c149d63d883b2a4e719b4368876aa3d747ac0ee52718f761fdc099526f8f620ecc8eb85a0a4570a4c1488498a43b1fcc07e520f900e2182446c88d0fdd481e29c840aa3fb19f415251f7914621b28fac7290ac547b600680c0a39f238446551cda2ca03f28e3c7d1119146e602e805f0445204e3e48812a363081c46d51a38bce494a8cec0d901f946063d4857d0b3d45ee09086a3059d45663ac85e30eb51dd60218774a2a7179c8e34b03878a2c0a496c3ab23e924ae2f791fc9253162c8d14927877246c2492c41b2455247e11691ec80f70ee403d491d806e467248cc5e32371245e2f19180922300d490e47cb813a1f2a485c249240d0f4e1dc83d2920f0ee48fb48ff8076483a47ec3bb22f523ee01d91cc91db1ecc8e742ad848e0ab213ec24504f909ee122827a88bb0ef422e48d3846a457a2d0c58b0b41231e1d5915287db0eec1f643f387760fca12ac24304a9095e121825688b30ef422c42b3848e0aca158c247056122e61e1915890cb00ec1e644fd877e13f21f7c3bb07dd0fc61dd83f087eb0eec1fa44f9877e13e227dc3bf09f515962c685648957164425547e190ca1f82431c86510c52146432885090132194404420791a6081a406c8d31019224e469889290af234c45c47f591a61fd2403c8d3100d003e42b800e90ab215c42a47ed90ae1fb23efc8570fbd20ee42b883a8f93231c3e448c3918e230a3f5c8c70fd5229646388a4813f23fc04f47cd91fe1f32448c8ff112120fe488883e91572444455487f922221fa470c91f123922d648f88b49097247c42548d9924e23623e8c9270fa122ce49388b29153249c454488d924e2232424c9271091210e493884291bf23f448348c191fa230245fc90b117d22664858898910b242c44247e792161f9a33fc9190cfd225e48c8896902f245c40b47bb922e1eea44ec91711391e16496878491bb24a43c248db92561e1246cc9250f0919fe47d867e8c8723b432145bd91ba16f246bc8db0b79206646c85bc902f235c2de481591c216f2409c8df0b79081e40b82069023205410347e19032081a3e9c813040d1f464088206813f1f8404f405b8fa2016a3e6c7d300b5003e3e6800e8f931f2400747c58f8a003a3e1c7c3001d1efe3df800e8f771eec007480b845a162c2d088cb123e202c0d581db123a1cac3ac88c9124e212416f8360a4db11e423b926b896212622b1c58d0ac514ae2c7852a8a5b163c29644a98b2212a2257c591095d12b62c884ac88af0ef422b445b877a116a22ac3bd08a913fe1df84fe8b3f162c2cf524b8b2a492a922c2392489490e1d492428ccb1654332522f875248ba8eac7b123a9484e3209212a3e30f148f851f3878a)) (q (ReplayFast.packedGroup 6 0x23f48bed17d08b1502641587eb278934be6c98df30bc236d49fc82651a5e0f4443487c110e21f7c1318dd51a2e37149da94070dfe060ca048dfea86b042409948479b6a099c4235433806a345aa18c5d1050950be38b86329d4704241d483ab27be0b4434c8ea2a85b041c0848dc127be379aa15c03507a247e403e52538df2494aa14c873284f219c1e854258f8e21e2737c03510e221a43ef87c100fe0cf49104d2f882610846974847908e39bca11cdf30bc2373a737c8471cde36d2a10c8450fa5507e2e48674a83b104c1e8541b8616504c18254198f82186aa0bc2651b69505608787baa8270ea41d59411822a0b42a07c03f0336112c047540da32e061aa05c8e910de0f2aa04c51f1b09501e028807ea8031bfc61153ff8ba21b6292bcdcf05a6495c9fc83ab1be637546e08413280237141348d17006a0144a038dff0d1a0b7c16e8d851b924ffc3a283d110e221b43ef88df00fe1abc9ddc17b27754ffe1d483a70392079c1478d5527fe36eaa03d3f91baa0b4c92b8dc11be6104ca008dc52782361416d82931b91501628c8de6a8030b4c1d482d905ae0b546ff8d851b921da41d381c903ce0a3c6aa8dbb00724ffe1e893f38dc64f1295dc7c127694a6e028818300fd495e1d483ab05960b242e58ea7803a0982737ce6f1be5029605282849d37025405e4e6f9cde3a361328d169cdf4fe46ea8e6f1b9d3a261e88e379c6e21a2737c5fb083639bc474861c9cdf00d420d886f07a139a62a384e89c830ea471ec65501620a1271bc7c10c39389e45788da908f36d49fc88470bb617b42f985f1075616fc13083a90b82006c2e1801d05a237cc6ea83a9050a36ec2fd83bb048a37fc6fc8dc11c4e147431d88171b0a37b448082df1231389e346868b0a1e389a6cdc63b102d364e1338db4965300441f148479652364c2a78b291b262ca46da93f9088a34bc21e82210f42132428793fd0a9a151c9f988471a65364e1f180411a2d32ce3ff81349873190422c4c37965e0ce461f4bc985a60b2a594cdb527f21e841108bc9087a132459493fd27e530d62e4847496532f2461b843d1b6a4fe41d5850f0a9e4ff42a685471bb6211c7378e690aba2ca46628c3902be4df436e9256908f36d49fc82210f4213241d58c35165233046628cad18721ebc118937d093a4aec4234c359b6a4fe411087a1099230d424e8d92986b0eac6578c3519662c9411987ad06764df4421929a9b273a342ae8e88979330dc6da93f907521e84110820f042e0eac8e8919f07c60044009850f27fa09840f585c90c1211dc2658ddb1b36364c6298bc9185631f45bd8c7902ce06cc115867d01c6500c41882a49b37083c10b81eb1cde39a46cd8e2f8aba2e2a6c9c3e7083632b474d855d1d4d30de6da93f9041e085c61b854f23a2467c9fe853f0a9607ac65b8c7b1972099c5c48d9b0af24ffa61bcdb527f208741d5879d0a1e147428d8537186e2c9c19c826704c6364a6cdcd652802366a6c9ce3d1c6e364c7178e41083617ec08480510d160fcc27e88a310f1500e2c880e3040d50060e98e6ea7ff106c75353fd8f2e085c9fdc50f0ae14fe61d593f78c264fd60368260a7e70eac23884730b92006c13053f18c92477a9f7c7450d694fb604793eb8036034a97fd2ff03b54fa62fd83eca7cf14bc9f2c06308154f8e04e864108b54f8604b80c0a7bf0ea41d593dd82421a8c16853db8c9219d2223c44727b301041f153d785220c2a9eac5ed0886467a9e9c8f30cb94f4624683e2a79f1d1433a53cd8266493435953cb8d320b2a9e4c37f17f94f1e97680c0a78b025406053c38c76487a9e0c3ab033a4efe38c835696b72d6c1c08b66a77b074c09a53bb8df20d5a9dcc41b0bf601441f953b78f1e1e7428d8720a76b104c2fd9220a76721bc8da53b18c0e102a9d7cbe906722be29d6c8df0d65495e92b852ca7570e2c90253a98e56236299ec20d042a4cf29d3c38b07022fd29d2c38102ce1b941558333062e48144218858991b2a9464684d319414b9635092e4a7471cac3ad53a18be6467a9cfc6dd0e014b9e07192e6a73b02ac0508492a737013c01a807f23f20f32403c6dd02be1eb411981871006201440388a9119a244c29685a30e0e0f94266861708a14e660e287410ae1473e3d491cea4c708cc03b84d524c54e5e11f9306a72b49e41da539383561cac1b053918736489a9c7c7b50ce60e6c3b8538d8de60cba2d0c7a90aee16829c5c7b1270d4bf611b84d325f94e261ea8522a70f08dc26a85a2a70b057c36e852aa7070aa43538308a5470e1c9515381a2c600b415b832aa6ff0aec1ba51eb845a06b42bc91eb0b3d4df619e815d0dbe0c629bdd0f11f4b3dac0e98fa4a6f305dc29b53778aee2ba29bac23303154dce36e8702a6e306d40f4411b823e046c11144e5899613929b7c15d02be30da960c233258131b6395872918d94db6118838b0f560cfc1d8536b875206e4111536983720dda97bcad3194e1344673491b837611942b948b380ee4bda2b2c7290f6206cc2b288bb1166218c428891b2272474c16c8758819b033499f802ca6cf340c56984d319cd4d960db927f81ca49fa998c16726614d8e063846309214d86169933b22854d7e425885aa62f4c5c1e852f5873a4bd293ac23924e94a8639792a0a60b333c0689304a6bb06e49175305999e) (q (ReplayFast.packedGroup 6 0xefc16782cd06b23aec7708ecb02120b94122809527863b3c415831b114a1f2476484fd00b21494a36c40b1da951ae0208ee2a8d30d649e15467812e04240e9855d026a1fdc8c6889d08b651962dc84fe9023181c20447cd8f9a2042a31c10903a615749e284ff113a1f8aa30c1091db23b5c76e809703a6157427f88a711421fb444288bf0176115c2698580907309444528838a8bf13f400583f2a8bb0b9c0e891a4a8b71cd42b654598c9211d2a2ac65508ed514e0d08195044551463a7857ea80b025ca0254338bf6106c02883f0a80b18e422c428d8bf6106c14653f185ce20940e889090ffe46929d9c5fd269d4d6e211861ca60720040995253815e02c41bb52038dea4de2685c5c10b7e12c42048c29803611d25fec0970c7245cc22c4be7873a4d6a5dac27f03820dc2482c8df056223ec1c386b490a71ebc411c3b10c97029438145b3a5261f4442c427985fa4efa12bc22b26050946087869109fd06c6a0188da814b218c48a409f8b6637046e78d55013e37140d880a504f236146e482db020e373c1dc800107520eac12b8dbb06b62ed45f3825104e209bca118df31a2e1084488923b10d205ec3e083570df2187a12bcdc905b6041c12b42798b66373c6aa809f036202946e28dc104f2372416e93c11bfd09e62d98dc104f21a3434894051bfd09e60d885b31b9e355404f8dc5014a0eac1388df304de345c2109433284606749e0835724a637fa052cdc91b8a370416982791b0a0bfc6ff85e70d1a208c6dd864b014a37e431a89049077237c47a48239b8a0bfc6ff868d0bce0b4c6e4883b000a208c35a93b3121120ee1ad868d056220cc48086b510471d4c6f6427984f2370240ac2b11076205228cc87b10a512863d78703122a218c1da42ad8f5e0ed213cc10705a609e42d8945e84f33724169810704ae36ec1ad803b056220e43ff945284af192c6fc85e528a906c61488d5480a7090c04c8053001d027e6e08001061e35543cb8217013e16c42f285e71bf237fc3258dbb04ae06c41a282791b0a14646f3810f28ba37b42b882af27e220e46ed88a5052f157427f4279820e00ec0999203055d06c63258dbb03620d6c14b8dc883630ea41d58be70d9e30a204fcdc1013e35540d8825785aa51620d8cd850362043c2898de6836336140d894330a3e37fc000830f0d1a208c41989010d661bfc1398df28363000418785131bce1a4415793b31071027e6e0810700760b5c04f813303031ff443691b4813f0b5c01d810700020c3c6aa8d0b030205fc0c18d17007a06c45fe945b1bc210e46ea8059013d06c6000804b00c6375430082731be6104ca28409f800218041dc824308220f44433887322ce20cc3dd83f104ae0ab40d8849d094209e404f8810a8a30f4412a8ea38f9e21c25fec44b28b516ce2d98dcf1aaa2ff416994511bfe0be417b8d851d463614a2fd4551b91516e0bd8183011e345aa2ac03b236a21c44009452a8a33554a2a93df1bce16cc6aa8bfd05a6373ca2d94131b0a51444129458a8a35144484545d890a37b46ed809d0c82157427f917708b5516ea2d945499674ecc659545b8ba202946dd863b27be379c34582d328b6361417a8dc9120b1d4435a890511e646f2a2dd3df1bce1a2c169945112121ad43a89459852237225fed3df1b9e0ea41d582c926760b2c08080231b0a174434c82851bfe36ec5fe829728b237b43a78df8a8b30a5c6fc863b28af5144659c8f70cc52ff66ff8de71b9e36146e48cb317fa515614a8df899671e5c3c782950ed92ff601d83a905ce1d444128bfd12120dfc65945b38b66179c6e745b3a7be0ea41d58dcf1bfe1a6416882cb05f204046f38d85007617842f285b10b66000412183a907561a6416882cb003a0b4c17b8dc91be635546fc864b1b76514c3fb889d09fa13fc292855b1b6a376c04e87bb009e016468b8dd50c0e10ec2055453826a07546f6545190de46a2a27c5cb0b8618ca9f6c03d27d951368da91ad0cbd3a8e0808ea2a897163c27e54498bd218caa23c04f030601e2412c68b1049511631d865c95db0cec1a28aec814b0ea405254438842241aa20c063281d50fe37f86b2a86f005400e808ea82f005401180d29b6b12149f8464b8752192c0524d938c76245a697c0970aba116a146c0510519319e20d9406908f17ec20b861c89ef01f43ee861c851b12741f840019b6a099400084f71a2e00c46aa4001a82e13dc0008d93108e36d49fc83a90f4208846f98dd51a2e50cc20d8dcf286e12242418dbb099237846ed828d093a03446e48c6706fe2e5a27bc8471a5e13dca1f8dcf091a37e2a1fc4f71a5e364c4238db527f237cc6ea8dcf0912120c6f08ddb0c7250ea720cd5b1c8235a2746c5fb0c3913de7468d551bf2211c6978dcf1b2637cc6da93f91baa50fc6dd863b2876378423d82170f2e15cc04a82450bba17ec13282631a2e3714028841b09ee1f544719407068a187a27bc3bb10e6205c3dd83f30d0e13dc08085250a1a379aa1fcd931be617747208ddb012e37b41438dc903ae1d5406092ed232950f6030940ea87717742fd84170c3a4afc32f4e8d9d1a0a2c6dd54398fc6463422c4e8d9a5e364c4238db527f237cc6ea8dcf1aaa121c24080951bc2376c20b849d0c821164441887511fa014474654378912120c2468de11bb637e431c849d013a) (ReplayFast.packedGroup 6 0x178428985930b2e34fc0cd81cf236a39b44338869231a1f0422c849d1d16112c2ac86f92769015628980551cfe18e43208ea105163872086c61f00fe1bec37e8e27270901566e98df7021a015469a84210072058e2f091b510d21f042da861c80ab52640868e870c86374c01c8df70bc246d443688df10ce227443985bb0b7216d41dc80b50b26165c2c480710336058c396855f039e399420980550cf20fa427a85270a5209a406e809509560fc42bb86af0df21bf42ac88db0896081c2ce8e7a895719e424b84910cb2133425543f18b26162463f8b2b0a9a332c37f86fd031220243c243e98b7216d4a2f426989ea0fa43dd4055839e39940cd80710b2616242cc8b9507da0fc4703852900aa09a422584911cf632bc592859d26460612134c19b0f1a164c2cb879b0ab209a439041cf8b2e1664a354163833601c401c85e1236a21b446088df10e21fb4433889d016a164c2ca859904a213e427f8e25001a04040b181cf195a336c599849104660614266844b1006201464488a9119a104c2d187770a59073e0cd803f00e202d42c985970b2a073c37c86ff0ab238cc22582f1092239ec0ac8cc10392134c05d410da9320434701463d884201fa0e7c6af0d661d2c1698159039202ec2c084d301b24d52086c5b90c86374c01c8df70bc246d4433889d0aba13fc08684f902c604048c6809708ae21b446088df10e21fb42c481cf007e066c31e86af0d661d2c1698159039202ec2c084d301b208dc8e3463d8336164c2cb86f90ab210e42258dd9093a37920e7cdd3007237dc2f091b510d21f042c98597039e346c210863f0df21bfc31e85588c7f16d430f41cf8c86374c01c8df70bc246d4433889d10d21f042da840f039e187a31ec19d1b8d073e6fb86fd0df616e468d863d0b1218fc46d88af11a2103c2ae80970b2616542cc84f909fe002c0b1810d0a5a0f9422884cd039e168c0708cda839f073c07892d10175240e47289029c2f0ef4a4b810f0f8938462cb85991c2e492473c41178b2e165408b4d43822a0b3a321d4991bee3ab4708851d1cba177c8da88690f82350c37c854d1cba02d42c985990c8613b424846438c86164c2cc8e7309ce3a3a739c41d0c31350ea4c8df71d5a384428e8e5d0bbe46d443487c11a86190c30e4d438b26165c20784210ab2066c6a14e118072147472e46438b2e16642fe85fb1c22492473944ab8956224c32154998a3e36226cbc2931b2d525e2ae8250a92b1a6408a82f9059d524e0eb80c0a92321c43f680c0a91f4f1437183d2a91b00f404752d18fb201f25cac0590c020fc245dc68b249a469245bc5950b3212742ae8b948f8b228c3e247c38f862214a024851824a148a2b1c4510ab1014e34688010bce0ee416f88fb020e1ad43598227035a1a3c15882af0af6158c1c3815d116e22ec42288510fc24df402992d0a91722041e954898bee205aa43c6390aba11523e3c7c710d952166078b5f0af23032a41c44127b152062e8850ca8ff4c0c438547d8b2a1664a3dc0b10caa11e2252c699059d03862948527094a128c8d840dd81ba03843dd52c9a5921d5aa3cc5970b2a47eaa3bc6d50edd493692686b4a8eb0cac19682b928e7096c2ec416582ca51cc5a1857d168d51ce2bc857b16994b8e07192e2a8df47ec291546d865a0b2aa35c43914dd519e906812ea8c3042434588128fb31f9c3ec545d89a6168aa26c3a50ee14dde3f387c2822f045c28649058d1a041c1e8886710e221b44198801120947ee1e391faa59716542cc92898c9211c2537c063080d20ae36e815f0f5e0d141da885d100a22ac487818b105314b420d87068ff71d040e283768f9b1eac39492ca8f931794a26468f8d1e1cac15843eb80da4a221cbcec50e05094e1cb922e82cb2b849bb8ae280b70d3419640578082011c0178015002613c41ee83e128d61a2c02d8ebb1a36345c084816505a651c417382e51da23b3c76e81d307d60b24167831b0d423b2402b8ed708ea11dc2ad857109fe454445388a1100222fc097817b04a612c4259920325ca1c742d2855884a73b645378b7b09aa160202bc2430082011c75d8edd03a60424345802f077e114c04b855d04a6518445388a1099a200400788bf025e015c2c285810e964b021f5cedd09e20d949cc8ecb08ee3b5c2ae864109fe45dc69741658082011c75d802f02ca1ffc8d281d31db9059602081651dc21a2c48489191db9059602080471d76042434583e1005e004c0b28ed708ee156c27f88a710020faa0b2c041008e3aec017816487d751741498ed084f7105c47e405b8082011c02d81091d75016ea35804100b618d43458ed704a622844428d2f1db9094e02084ff0aba3b720b2d4671db9016e31a868b07ba0104023802f00220efc32486550f9a0aa475d8ee11d9604242f18245012a4fc43e4921f04f6059402d881682cb010447787fa80b70efc44e87bb09fe13f40b280df04a60fac8e9884b00b51f360088015005e011c02083dd28de195432486350d16346475d8ee11d963b3408485e3048a0254a39835d0f9209ec3e688f30ff7245c76e47cd82121a2c1df88a10ff6235c3e184fd234a059406f825307d607343e647c98b9218d41df882b105222943e488d709fa14941f5946ca8e70ac441b93c2a8df51bca38cecd05be3aeaa37c2d30caa19242e885c90d16)))) (q (q (ReplayFast.packedGroup 6 0x54562808558aa270e24a6355118c020fd28cbc18b232e1c0a88cc1770659443654384d1182d03de26a87ad01ed3cce799910d082a446207bc2370b46459407b550f823a53b29a4c22b264f0e3490248b5916a216a0fac1ad264e4d220c6c365060d06260c681f5031154360fd81daa8172114644480b8f52202a910d40b2441542e60b8a8709a6307aa84cb19068a320aa83cc3106722c7aa82c7af2565540e8338ee1084240c2959c2312565540616f8f76a9ff41047c082df1fdd53f6020808ea9f7017c29b54f9838a0de28ccc6df233222ca40dc81b0c3951c6a388ee2a9ef08c4a7a83b0a9b33b64a6c9028a9eb029438354f3a99a307aa78c15f02ba311a1cbc6ab072e168aa77c06b0a66102aa76c367059d53ae3d386ab0e0553a636f815d2361539e3d694e58466168aa71d05705b23fcaa6bd00129ae3b3aa70d067207e104c81854df9d463ab28e5d1ad07a521ee410887b2395537625b806d0811533ea678ee0a97f004ca5f54db9dc6105482054d9882a40daa6bc415200553562879202a9a71e2c3cc86cd0c5a1c82a68c0331da5533e20d903ea98b08c4a625265a4ca168aa66c2392989532e08a82cca99304440ac50ff8836108487f54c7a48a475c89c54c58f624af489c47dd8fba01f2a61c5490a9a13b2408c04f2855046e08d850c8187053c18540bf8186000c05f443b8876018c40851f9a3f2241a762cec50b4553063558341215552fe00d808ea97b046416647d58faa01f2a5dc063081152e63468107056152de75183d0a537041c94d477584921dd28a9c3b922a5149e1df85269c2f091c70b53598b1e4d622b2c38b0ac94d4e119935296071934581492d8baa24b2493c5e5124d50fe2ef943e9e1f08d478754b5812a524a46dc5e311b54d6e2ee935a904b0b9c41253f18bc64fc292bd42324ad22ce11788b2a54b08d495252c389aa4b0a405c385101543f630190fca9671354640549d823a5272a35c22d28d54b462bc92d09d5b178475654b1807246d2423c5dd108d52be2ee91b6a5af08d496b4f1182e63c429bcc6f526f1016e0b6805aa7270e1c9c953c185fe4f029c7c737271d4a4e1159292a61308f498452d5845a4b5290bc3b9242d44e63d89138a76b137c9da51618b2a4582a56c5fb0bfa41daa55c417083a4092a21c5e1288552a623180e50989529e30186050f45111e2f68446a94b17b48cf4c898dbe0c5a55dc50129452a8655d8c991542134c6444c8d957e3232a51c1bb0ae12aee55d84d509a2336a55dcacd099e2aeaa50c2e51dc517362e685c50c65527e0358406959f084c10581ea957f2afc56784d119c12b3e55f8acea3df193423c50fd8c8a17a42ec4abf89aa133c55f50fb8c16102278fc06704452aae5558ab109a232ba555c4d5099e2aaa78cccc909aa2aca788c259065912a606c84d309513c3e1d691ef24513c367868f0f21fa106c78f4f0f9e1a3c6478784171e213c3678690fd21f63c7a786cf191e1943ee87e842321f5441e829841920793c7e78f9106a1fb107c87e51138826107481b50fd884210548894f1f8846106487e4f199e3e3ca42098f189e3f10742088f1ea93b086410b949ba5ca0b3aa48c231030d4de62889378a8d715e42cf5465845608d41188a54a8bf22fc450543b86fa0dfc5b153d18d0217629dac45f258e4df62d58209041a15cc3c984c6a3b31ec48ec53158f161e4c3b552d1835a077611681dca5971eb49b9529b8d1a0aba8f5c5930b2a32645bf857d193d471e16f8dc29d5b104c930429782120a5a74dc2f305993a3e1328db89d0b1a6436c4e679cce146c6e94e7f9ab2074c6f84e738f5a47aa733ce6704c636e2737cdf103aa3732733c4a3082617842c985990a3e362401d83d110e221a43ef87c1108e371c6f284ed08964a6c68d4e658aba51946974e5d80664a6a713c2e71c4d128e2cb85990945389e0ea87531175389601d83d110ce20cc08382af26fa48ea3fcc7d70ff138162cb85991c62492470247d5a2ce1f52255c5970b3212aa70ec5970b3229ba706c7df10f9381e18d82ca9b3717c402293d099ff16542cc848323e532b612285dd1b352cce19f8b25830e205690783b08b773a142ae8ea08a5316ec5d84527821e1a4440a405580aa51f459292cb090214a46df92cb08fa379459992cb090211f46fb8dd30a4e21a43e0841d0bc2346c132861d0bfa36e2599d2cb090211f46fb8b330fda21c42938dd296674b2c23e8e9b01e63792592cd891bfa01546fb947d1b7e37c4592851d1ba52c9631d80950bba0ee401c872d1c06144c6f592170f7a219c438886b06b222743f688f3292a03043318dc30af60942488d3152441236e3a786ae8e5b0ee46c991ad242d1bee31d943a8dc71a2c35946438046056231fc8710fda3a6a2ddccff0af234122cec11502b1162624e8b948ac352448da45278bc2149a2afc4211cdd14a601c8dd28a4f0f442108413083a399c0e78d3a895717f42fd84a39b7249246ec43f384721ec41da91d724890fa637183d084d3068c2ac405580aa3622086cb910af2332a02ac51d0c8652646e980551bbe00e46fb85e10772144c2cb85890b32025c1f48ea504d21084488886710e221a4439918d0fbe1f0422d84590ac2043473692491c1a0fc62fe861c821b17ec02884a3021a0fca1f4c0391a5e22048da42699bee) (q (ReplayFast.packedGroup 6 0x1834342561786b63fe2b0ac60b096e1a12b09d6131db920ae118882a9873027461c524ba4965162b09cee31da63acc75d88ff1d991f5602787d4ac230164409560f812a074c05d560d8bce41a2b05c04f00a23f02b04c5e50bc2419ab03c68b234557e646f95f18d161ad2857c37f2bf1421e8578ef908424312775d0871dce3bbc20e8eeaa10f421c21195f0ac0b58147848f01083a3c12b02d6050846108486c5605a1be107c8754b0986762c228f2c4bd23c941ee028804f20f54bbe01d91a2817b18ec04a92ef0179580e2f291fea0ef01440279076ac031b4c2fa55ff868a2caaafec44904e957ee653833b186157e60d5825698ab053c91a4ae7835a06ac62a4ad9aa9a107420b90ac93bb277457340a58f5e02941da49dd868a2b624b9c239046225ca4b3c96713b957de4d18579147157d619d8345160d259e1a28966abe7312419c8b48a57b4af48ea55f1883e422aaf7c155061551d611c87b10b46475c93a547388be1312998c3472abe51d25d0c3472abe05dc88c90f928e52dae5b59331174157b611c823104562b8aaf5d5eb07020e345b955eb98e20dfc5d655e98a0a1562573cb6b06722b9a63bc2d1061127764ee897c96ef31dc1c0838d16ed31de5d9837f18ed54eea9d830aabcf17bc742545da8ba2452af2c3a523c15176431945c872f1eb41cb4ec58f5a3b14965479f8f421e7c32782852b3a02a411155e3991257860fd8360abbf06ec94040a5814a1c12aeec0a529d5576e4259392abb3016412a55d780ee0622a05c15503e14b3e1a1940aa2bb457496755d58d820c220edc38f03b529ae1c0838d14d5574e35587a7046a0d049d595d1814a4dcaae7c6450ce957361c98376ab9708e42d142a784ee0a9aae4c66f0bb12996ae4833f06822992ae4cc23068a295aae3caab153957160a39230aa770e4ca9d55718f261e641c99511856a55c41ba4a8980b25442534ca8907160e345344a8994ea0e2454455c3841216aaae0c3ff00dd56fe2678ac2a37718e48dd55bd87f601ba9f5c01127d5282e31d892693ef284c4fb8a0aaa2f104c7464ad986762b624b3c33b12cd277619c89dca9db1e843cf8799065e088ca8b94ecab770e4c15a8bb4ab731b0415c8304aa2f1e843cf81192a2d51363c9878b289956de13f80b2ab3b02b4ace55b58f5e0ec2ad8d5b1172656ce1c08b70ab6354c41bf8c64ab5f0e045b755ada2ce4ecaad5cf8d05be3feaad4c6990599569e19d8b0ca9ef1ebca7b55a5994e568e1a28b1e988f1b7436f8c46ab433c449c0559f981230142bb8c02ab3b193c142559b8bda5572accc60b0809561e2df9586ab2f007c00d801104b2458c03755958f261e2c35f876cab273c44496513fa27e308c1a2896296f30df41c4838b16f12c960af8b24ab230d141a08af8ab1f0564291558d868230caac5c7af194d56262f4955cab0f17043425585984a0e345b249f7899e27daac1c5e5285553061c594c0a6030e241c58bb2977f08ac1c4930128b92d4e5a9838d177d5606ac08b6506fe2feaac0c38906fa2dd2abfc38907162ec2abbc7a10f261e7c3c5957696072c0c24b557d81460284111557b8022004c0745579823a0d9c16455778c220982abac23b028e0d4491981ed010e02040da81b7005a093418155738552474a129c2b504a655c6109832aa433486436c480f868a203a8aed15d2745076e394857b035a076a606c577181924a62bc81ad125155be1e39399147d22be4578860a81b5034383556d849a0cbaa6ec60b29b9544e00f8408a9ff54fca38841929fd5176115838907611dde1a48776a56708dca2e52238682544a414c5cb0ba21a12407c15f0dba08c43d7838d240a4acc42e88ab121e20a20edc1db101e488aab5c33f184555a636c9142aa1b13c44559384a8171ea4096857d2a191f4ea0587d28c970d149b686ab0c95149e1238526aacf141c22f856caacb04b4aa4556380860562ab0c1b9072a0ad41ba555f84920934194550d844e167c46688cb100a47a4a868186a64b4e4c1c381ab264955763018632a7a31a0c9e8555b857a0dd2aaac1772aaa480aaacc33f1649555e28394a2964b08c459255558d460cbaa93c3332a4d2c9609683891649554e3c5879906a61af43905111849a0f1c35185d8a1f30ae4195477785724aa2384d03d082a40ba382c7090eee1c1278bcf172222108487c44ad837607aa0b3c0e302ce12b2aa8c15f2565553e03883e508a154f648788e12a7953161a294c4aa7b1aaca9e44ad87ce1b94256554baa961562aa6d0c5216e104c857554b8a02480aa69c35329a5424e1a39092a6ef4ddc0605549a81a1c0aaa3c7ad0b455516011801d01d1424e15a91aaa10f424c2109086aa8705dc1975541aa6e53fc20d9470aa6f3e2ca9b9068aa7f415c7c282df1fe53836706807caa7b1d5c3be8702aa770b441834f6f9ede1bfc7b8553980c61312a9bc2df1ff1223e208902e895b223c2565535868a0ce46275533a226414a8e1d1c3031554c62be838d298d444e8899028aa5f057464447bf80fa1f5c3df552d87ce54ae36e852caa534924228552787125332a92c42108364092a91ced92052108482947dd80a21f7474655218dbe0cf4383551f87b6547636b85f4a6474c8c0c3551b8dae54661ef85f4902b08c40968389102a0622a8bc11d044543363aa87512199) (ReplayFast.packedGroup 6 0x136620f8d4689af181437685d8851f13646f7828f1c0216442c584d70846226a26bce010bbe0a3c3a7945f09ae514446088c311ea242432d85b9229e5aac215804100c6023c28781a31c71136626b8e01051e13642ef858f1cb6517c3a78e572d5e14bc72a857f084634ac6a88cba8aff3804b4c828e89af380426c85910b1615fc4408e5327d2226426b48818afe38042c8858b0a1e5ac444a457f9c020a3c26c84171ca639c4a2f96ac89b3177c20e966c851f37ec14a8881099a0a3c24888811c02177c2c6858b1aba10741e5886710da21cc46093e909b239c46b3858103ae391a26cce01083a177c1e58867113a5a3443488970afe13646a88e988aff10742c58e010bbe0f2c43688c10b1a15fc3a98d290526358a694c41d0bbe0f2c433889d2d1a5a3c0798d29052635447244d29852634a26aec28f1ba1354603184390b1a163c2c5852f27ce29bc2e5845f19da14342a58015011d0a3e4408d81091a120414744d99af213646a0428f851e380226cc5910b161362147c58d0b161474287828f11425a346b98e991cfa369cb4281d3110e23042c0428f8b1a162c44288bf1b4235e46b58d510b0211740ea8d5d051e358a6d0c8bf110a16342c596851d0259f46d04d819c0216342c58e1f1b023aac28e850f1b5e3a7c0e9967f2d19136621184d89c3f380470f888711465a8270fc88109063a0c22e8e1ead6321cc44e93e92d1a39aa440d6b12d6e2202b5dc6470c9215b2b5cc6490bb1226644c8876ad6f5a2c2c7858b2d6e0f8c2a3853b19715ade2c5969307ba14e463f44d981e61362440d6b11ba237ec44080392d2d220670085df11023774324968b23ee0f44433887327d219d41498dd71bd214bc2c6858f0b1632dc65c96b58e6a5ace3da876e91030a542ef88810796219c8c6845d05163572440c0392d0a22041e848a5914a24229f3c43927cd11762c8858d013a190422e56b1883a5a2c20784231a1e3742b54c2e5287d343e1f1919f27b2343c02b96aaad173804b4585f12d5237eab57c63922e611529e7c455279e5142b56c50f1cd55aae2878d3cad53143c6f7945f1bd15a9e02280d2ad4b225c44156a38b6e1862b50d68d0a1e3a7ab4fc8c12d21225644a84d6ad3b46344779194ad3710e4b44c03f2d115a2eb458dd0ad3316442c5889b89ae226c4609450ad173804b4585db2cdb59b42c8858b09ad454e9f4887322a55a562c6858f0b165a52b4bc2951aad391e1498e46ad2b32442a38cecad27163c2c58c7b0a8e32e2b42c5910b1a5a1270fc2891c3d5a46a288deea3ef0f448fb968cad1f16442c584d92cdb59b41e5568d8d1616342c784f8a8bf16342c7868b28a2517c27c54518b1a162ca28568b9ba2103c20f84111a32375c2df93e50a5e37a403185db0b1a163c34584f9114621b48da91a9005e361cb44c19b011d5a1e07995c688ab16442c6863908a94fa62c8858f27d15a1604b8456ad0747dcb3d56818a7a18cab3fd45f0b0159f60e98580acf716342c7810909f559e622b93cfa31a22f20d7c58d0b16228445f93cf0afd026e8c1809b04fa06bc3dd56778be2121c1f142af8d220abab29c63908b5571e018807c8abf17f402788670abe459c9a747d381c6594a081c1050206041c3e94c79ab8e31fc2698c78aceb38f426346c58d721b149e8567387561bac3d1545581625152845c06d2ce942161d187729dcf4214845841b1dcd54960e988ba8e1359cca928708aceb184c20456739dbe3b4c2098ed4ace33dfc16f8fec8d3f4b94165469b8d3e1a6c3d1566f844e08a452e566d913221aaae8c6950d261e8aab3c2350f5e57441da4acb8e72559a54bcacb07022a5a8fec0e323f9462e42e8861115623449a692b31d1a462c47e46e78dd21b9c2ec566b876a080442e88050c5559a611a8339261e22caae4c6692b914e5611a93948e0f1b743835395a72a03f2a95c85d23a94d360af952a8c5708bc9a646258c4a18ac8f356678f661daab32c34523a9598e79b82df1e895406a808fd0902b0cfc40a56618c9211e2accc4052b32597e30787a2acbb529c3195655a74e5952b2dd10d180d58f6131963cacb308d41d95657873e051c0f8565586fa3172b29c67d25ce20c41525651a72a03eab27c16d0349593611a80a4a52f09cc13881a481eb08d494b80f4ac97181c31955138b9e544ab24c14903d9591e34c82d0ac8b10142058067098d53d6a7a83b4ac8719cc3b955e190ba216442288492bc20c5ab20c6c70e4158fe3638772ac7b09940d2563b8daa1dca364c6c92c730e843b956378f5e4af611c92bc9ccf4b8c9738831912620c209bce671bed04c609b8005026158d62f884870ce94dfe0588e3d26fe00b2b19c381176158c667d8d050af62ea2b11cca5071a2e02aa6d54d15b242c420890baa88f00cca2348258bc620929f8c03727e1586613f96228c9f193cb0c56038cb2580a87cc6ef21f154be19e952eaaab1bd4aaa52ad8cfa4ab23bbc6ef0eed555e39c9556a2331bd488c491b8e7a246a9aec39d26b903862c880e0a4e7137493954fb80c653eab17c6d5061543ee25b90faac5b328464d8579170558ae29b8558998b46b41e5463f8c7e0f42086c10d198958a6631837f171d589e0c5920fa41e0eb2b12c8bf10d5588e0e095ccac4300ec7c2561f86fe3182b0ec3a10185586e0ab8048ac33))) (q (ReplayFast.packedGroup 6 0x4ca65f7833f16194c7601c83d0a637079cab1530f998a16ba974cf8b05b63fe2955c039251717842fe8e88839717941e541058396041409a446f88de131a92fc03b24bd49c62698b36a387057c8e1934ca4bb08dcaa351f7a4ba04c28cdc6f52a852446210891128854666a0493c2a317184c13191ab04c1451e258908a9a1702ac25a84728813342c25883e30022004c61a84089d0710fc2774e5b8ffe04c272bc15d284254ba0fac57b03e92d6e5bc8b5a9cab1e5c3c7876e9ca7025ca494e498bd219d2723c0b50cb2125271cc59725d1387e97282d09b4f170c33a45099016308a0fbc68b02124f320dfc1bf0a1215ba07fd535169d03e607c81f701fd36860ae87e086eb084c1ba42578f5606b42bd82568efb1df41b04d818862132a6bec73b2ab515d602785e1084250aa1c2c3850ae925b614a81ee92d725b44b5802c965f35f4ab58b2e9afb0d041a28afa9af306246b9c231261d0abe08782ae9ad7192423b4d678c4e18b42ec4d5d8f220dd26a8c24b053134ae2489661093133d62f0960c99e3174c2e3867499df17242e0863299db1bac1954cd7856e0c9a643d2f903d131a63a29444988b090c027818324e1310601b81d101812986118823514c1305643088d12716217448788ab100a0d143d6934d02be1c1c96593750bbe01448c541678cfa059a5cdc3cb24a250fa5c4d2ed27892d0e12280950f752cf6121961096634c6c4834b278f560d04902885d2a7a216a54fc68b09fd297e2f893da921b120cb5346cb837e048a2bac33705561b7c3958575121a53aa2bac8431092578a26cc57d045a473a147c1bb047a07b2101c6cb0d7617620d7c575051e06bc35387830b2207e4101877b0b1e14e42a3854b0a3615246438cd716620d148cb807119ea1364509c6070809208e0e18c408aeb0a3c2c8858b19c10a3e6ae828f099a4b1c0d7828f0e2a2a7c6ae88230f161e1c3c4878303f2080c3bd858f0b16133465c8a1114261a9c288853f157615d439c8a5f08d60ff436b85d8953f35749da858f0a7232ea411c28f035e1a9c34c8a9f164e1edc3da85390f121e0c2c681f90ef6163c6798cf1167a208c2c7858d0662354419d92a918892cf62c6858f06f60e341c08b9b228e31a2593c58b153e1634266828f0f121e2c0d786970b1e33b439c83f70e2a146c2c6858b1932163c67681af0b86172c3c181f904061dec31984d900e214fc67e86a71686465c361834318352a7e0d78697051e1e2c3c384cd0aea117ca5181af0b1e1b0c54f85390a9634ac5c44a9f8b1e162c65c81af0d761b0c353878303f2080c3bd858b0a7e297e5c68b2b181e332c1a195648aeb130c2ba84c68e732254264428f8b161ce452f828e8e732a7c2668b270a021ce2593c45f14be162c6644a9f94be2a7a562c5ef0ce92a7e2c6858b0b1e33b460a858d0b16163c67681af099a144439c4a97873e07b252fc539099a16ac11f81af0d4e1e0c2c681f904061dec2c78a5f158a2cf4b4a854900ee2a5c6784a5f899a16ac11f8209035e1a9c3c181f904061dec2c793b514be5a4c59380770a9232f454bc345232d297e0d786a70f0607e4101877b0b1e297c2a385490a222a7c564866527320d1454b8cee9aa316342c78345167934ae101877b0b1e302caac8b269a53117c2474d0f838a1d041ba4cf5883e106472944d999ea136472f4cf5883a108c6954cefa32e108ca7b4cb78d060ff42644caf878a17bcb5c4c41837e00b260ac45f197115d610a84bf0ae9287e2c7858d196d226e06784929133130c2628799112b086c29b473d898613143c9931c8e7315b42b78793265115fe0e292aa835f15fc0d7889a851f163467d41afad1606bc2bf8739051e16442c5873d143e2884280856f0ada084c3c884d70a6e181c6fa473d899a06bc39c873d098e130c10a852f0add1cf60d787390f264a2a39cc58f0b1633d42bfc5490a8e14e444c81af099a15fc995937c8aff14e414785910b1e321c66b854b16620d1444a80771571135e39c873d0bb106be6208539188230541e2828f2d1616442c6858b09ae06bc72f8a11198232bc235846d0a7e14f429d85010a462cac6658c7f1d3a04942bf8d51082205c419e83431cea30ec6078531266106be14784d7035e143c74e41af8b22162c60a828f09ae3aa4657858d198211acb458e0128be3abc0d7968c89af310460a968b0b16135c2218d0f18fe14fc5958cd580ee2ac226bd68b078a310460a858b14221644657858d198211ac26b828f19aa14fc29e85231656332c0928d51067a0d0c61d8ba1181d33562c58c150b1a33042808c418b16163c6208c15197131061478c150f0607e43bd858f0a92152c65e8d29164d305660a8d5d08be163c2c88cd4982b14e460a8d5d08be16442c5853d19c530566ae828f182a3aa4147850119de3a7260ac53b2d160f146ae84650b16164422f8539143e135c37c828f1c02305467285010cca084cb258536982b162c22f859119160f142328a1f09ae1dec3558c150a7e2cd45d08c41067a466455e4d5d913214e444d4d518f0607e4101877b281934a61a294f499df0a3c700945f2d1a3abc4518481090a21b472f8d7d1187179ca58489b8b1a162c67d48998b1a163c6774897aaba18cc30384c8912b1e0c0fc82030ef6466a440c799097a14da2bfce010bce0a3c017803f23ee) (q (ReplayFast.packedGroup 6 0xcecb1b40df81be290c2a3849f00420f0400c83c30b9a023c29c88390b3e25844c7893713321364786899709be264a2cfc53914a21efc0aa859f046225e241cc53914a2127c3df897d134e25740aa822f0b3d1efe3d38a4c8b3f58442cf83c3078a24c410a87bf0cee132c51247bfac2220e445487bf149a1b745184931847a2a5a456c395266922a62c7858d145120e63948a3a8f7f08f446c88590f7e06e41d9838113e11efe0f6837b0765167e0108019011e173450384f589ea28c41f38a3b0b3e25e403b89588b3f0f0c1e38f1d0aba3c6a27ac4f507ce28c227ac3c107860f1478b44d989a201dc06c822f02be54b490e88ac893f294406f849f1485129e06b89b6893f14e42a38a31149a25e44078a0681c3008400c808f07820f0c7868a0681bf037c070857d0f5208b42cf88d5076f218c94940e181c20f041e383b72ce225821dbc0e107820f1c1db9671134d0ede11980df0f5203842cd858b07820f0c1e283c7076e200c40288a9119a539c2cf84cd0a4605544f3899d0afe4cdc2b6873d1316084c3c88997275214dc24f934d13310ede07083c107860f1c1db9203068a59c411983c1078e26640af8851030d0ede4b3823307820f1c291812502aa061c0ae89868363274403b894081bf25fc4fb8a530f5a08cc49880e10b36162c1db83c107860f1c291812502aa26a426c88cd1196201445591e9107227d425381d90362061c0c2833d0062277c4e09203146a15644949385081e036c06b80df09ea1efa4fbc3c3078e057c0ae96a0836320e41e183c5078e28fc99b856d042608543c887230f2614dc2658a35144e06c44e044a7935220e426c88cd115623243d6859b0b160f041e183c5078e5a2c50c93370ada124410982150f221c8c3c984cd0a6e132c51a8a270dba4d349a984a711b127d64d488390466166c1e183c5078e02d40ec968b266e15b44af8213042a1e443c98537099628d4513969301b24d4a41cc1a7035a4cdc51f44d98f5a0f0c1e2946b29ce28fc266873d144e4acc4af40e187820f1435380e112fe294c26c883929ce133450c80d1092120e6466890f068a20e226cc0e114a625fc35384d9135120e63d683c3078e20e226cc7ad04660f0c1e3834509b220e638192cb0dbe5a8226cc913122a2344431946b076255bc1bf89f481c303843d486a70b360f141e384d90ada5a2c11c9245119a232c46a890f11c2218c41c89a7147a0e349c94839907225844f383450e0520e61c6932727260d144b844d98b3620e499b968b0d4e1c8c26c838d1349279e1e183c70dba1b7cb4748398f261c8c3c887a90b160f0c1e283c7034e084c10a8537099620e42be8961134e26044cc8997046606c60af86dd036120e61e18791078e084c29b87230d4e1364922838d119a25844d38999121e0d1496541b18cfa06c2070c0e10d4e04943478125005600840138019073e07c4068896b024a0e7c0f880d10f52166c1e183c50466167c46688d5121e218c41c84cd143608540dc84c513ee285c29d83452b6a4dcc4f34a1b899a0e7c0f880d10b360f0c1e281ed041a13144fb853b142e0d149b98a1a90731ea4119859f11aa218c46787f3024a0e7c0f880b52cca257496b89be81c303840aa88390d1e0e7c7d1468fac221a3c507c0d127fd20e61bd81f12c2203447c4868f8aee283a070c6a70b360b4c1e3851f01c20dec17b82fd1f365a2c7d98f93021e136439488390d1d136626c91cf046625827cdc7a907860f141e393370ada084c3c887230a6e0cac26c8999130e25844d3815f0dba0cf4119954881c31ea42cd83c3078a0f1cb5e8f9d1f363e847d1857d133a258499b856d0466069c10982150f221c8c3c98537099626640708996ad7b5af42cd968b1f115af61e283c70afe0e041c6898aad731ec43d58a4884af0e3412b49e78702279a158c6910561286e4a684d314354bfe97f9658a7271ca43d58758a6bf4d7c9c9521384321e8a8b7c6eb065120d61878835055d20de8b395d8906b20d48b795d88563043c1ad82b1106e484aafcc7c7079523d6afc88f4ad6f06e41b84b798fc646346974b5b96b62de2b58d1a70ad95abe3d4892886eb0ad419483270f220dd2b56d1f900fd5aae2ae93e2abb31804aec56a78f221db2b50c9df240628d2b4ac57d0aee5a52b45c99d2d1626a2b4cc63916795a5649b961112a15a2eb458a48ad27290c2698a24ad1f261c9018998ad1715e451f5685a0ca3fdc16c900aacff3d4c2ae8f4ea8b70f141e3945a8cf74b54405867a933b26742bd857d146d26764d08577133959c60aa8522acdb0ad418256418426082c0f6563381a2125ab08c1bb266d58363c984caac1308ec0a381ecabc70ad467655b7a6be474a9e4c4a522f60474332418d831a0c2a5adc38d16b52de65ad8b79279112b611d84acaacb55947c782dd1ef1559616d82e71ff90e1e1c3915ca8b312c4a2c555b89aa55661a094ccaa8f54f419655438a5e148aa9ec60f0dea4f92a7bc1c12b6d53d63d99640a92702bc23c440988f61022a2fc4cf183d5086b389032a81b191432387a2a59f0e3c96754098ce219ac2ec53ff873e07c29f3c7870d4931d636685f496eb4f345ba838d18e94f361bf9632a6eb17049ff5329a6520ce49ba537f9c7a0e4c9bf446f81ca11ba9bed60920621774817537586662c02995c78706ed) (ReplayFast.packedGroup 6 0x133495e45cd9dee104c77e43c5882a108485d402b804e15440158978854f125c27441b1899613b2071c551004d00ae013854d01c60f0c1e381b124060a9c01589e1128e26c44fd83c5045e035c2c7815f0fa21fbc27a89ff12ba03f2015c2a703620c34010801902f6023c19880270782173438b826722de3b4c77185d501c600ac16782d3004e1be41e183c70bce192c359868b1db5192e48091671d92576476a45cd87860f04010801902f6023c38445c584ce1c222bfc7930edd127e210908e878b06cc0d589fd2c22263a153c95900ee281a0d8c33913b1038e19c80e3128226b427a89d50f6206140d889d112ba4e1c129d16511a506162a6802681c70cfc0c2893d030a009c1e283310786578c10d80e32ae2132c4a540e3804e0cc407181850a920f1c1e2857f12a2009c15a916f049e578c109815b0dd6094c1ac895f127225542bb867d093e491449b88c9072a20b41538370830b0614071833f0662272c01382b522de093caf1815b0dd6094c11883c7078a15fc27a96b90b9a4acc464882d23fa26d449485c51301173601386eb04a6578c0ad83c7078a15fc1e19203115228dc52485b3134217160aa87be89eb1524013418581c60cfc19889cb004e0f0c1e295e30436192c01382b522de093caf1821302b61bac12983c7078a15fc1e19203115208c41e089b3143a289c27a84cd0b66265c1ca837104ee0a8441787bf060a20140928717030a01c403b845113f116ce0d685b289eb009c3758253144e1eac4d982b522de093caf1821302b617341e383c50afe28742d196af1192265c4168395054209dc1b840e3867e0ce4198802709ea1bac2e280e304a624f22e2c0d507860f1406b80d91356192c4d940e392be13d406a833107860f142e28939127a038c325d5710995038e01380e30b9b152451045c589ea0cc401386eb01aa0f0c1e28939127a5a5491b80e306f6252cb06951089eb26b406b8940893f257cb57849e89b31bac19644a7806a5ab224fc3c5078e25442bf894483b31c9c392881881f31b7c19d870281c31e443b740df8f3214da013ca4d01c2153c070853f03b203e401380df13f6244c24f894d24ba2354431834d24ea58dc1bd8341138a1b54061449f804e076407c80e10a7e27ec4e98913093d038626c85cd01c213341e183c7094e480c0ec80f912ce0f0c1e392030f5a0f04ae588cd121e13d43538523024a25e411c83c3078e480c3d6926502ba276227ac7030dbe2762119c23324c9136629d84a7804e28c21d8c44b0ab107660138539146103e601380df145a14fc4ba83c3078e480c4ea833d02ba516c51b8955045e03e440188b30a7627fa07cc955094e163442187d112fe32240d982a926ba27b2013c0270a96290c0ec80f909aa256207cc7ad004e037ca2d83c1078a03e44a884d90ce60ec424b893d016a034449b822d035a15e4739891f0c960b9c76244d9929203e607c80df004e0ec40ec840f0a960f041e185cd09de3c340d1954d0682272a07cc0df07820f143398497016a037c01383b103b2516c068867301f10ec61e083c70daa053c29140f9846e1eb49c388d510c60ec41a080f913090ec63d68ec50d4e1dcc1bd83b081f31eb49c388cf0fe6233448788ab046e03e47398341138d03e636e837b0ee603ec07c86a704024e7c20d852c83b3009c2a78a06804f037c26c897d0b8a258c27a897528b625c44b0898b119647a41168579035a1b541e083c7004e21440ec40278056008401383c100320f1405a880b12d513d629285c509e9262e3d6946a92ff26844aa81ad094e1f422e2c97d12fe201442e85c50f5e0d141da497f81be25fc0af86d507820f1c1a288512921261e2ef942511f925fe26c89ca92fb136406f89cb07820f1c36a967089b313644bc496f852a25a628f81f089eb037c0158021004e00642a384f512d524c61d28839852a07c227ac96928b600841e080190786023c2e684f51e1a137c4b7480b8ce6125a325c7ad28d6232c8f4822d0af206b473982e103b113660af83430dba1ebc11884d9261a0d0c402890f030e0b9c38144d984621ebc1a183c1078e0ec4599885d024a243c26c87028b8b089c117893681bf29444be80df0a96153c52185c510722824325880b147a15dc1c592369073153c29f86dd13f6244c41c88d510c60e2c1a09138922713544a645c592fa037c2a5854f148629342e2891311a220e4498895d89aa281a498d695248920e63d495ca90170f141e3857f2c2227cc40589a68c9713544ae45c5868253aa06fc9791262037c4be913f0baa171436c838b26da2174402864b1072269a325d36d10ba243c3d586ab26e6192a498c0df0baa171436c89309073584441c8a3d148e15dca63464b87161e9c1e083c3078a0f1c325893104621b6c4f38b270cb2148c0928b3302b614dcb198a0c92fb037c4e5493180560f0400c83c70392563a41cc3c1078e148c29c81251466057ca48468f8f32132a06fc0df0a96037c5218a5106a2153c0a7883914121a3c1f9923706760e044e887bf13c11a3e2be868f131d20e60a7835110725a544ae83f3246e0cec1c089410f7e251241cc14f06a220e43d4938709aa233c46a87f310c64b5c94980b52cae269241cc9bf12721ea49c384d511aa58dc431833b2cb226b41c089af0f7f0e4c2cfc2b5060513663538522893f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9e00c86e69353006495746c580321b124d3c0192661269600c8ba093430064acb499f803256824cec0192ae9266e00c93d09333006487e499780324e0209cc0190271265600c9356819b00640664993803249ca4c8c01926211dd600c877492170064485498f80324802495c0191255262e00c91e6908700648c4483d8032458a0b4c01902d105c600c8170805b006401645d98032176218bc1ab05560ba441e884310920c5a4c4d6631eb526160af87b1258124763a785ae8fd324743a787e90fda237c47c86b50b72245a4c1cd931076236a4c0d1071dbd25fe149810a92fb0934124834b22dd25e620e931c92eb19941d34973849a09241a4924092c32584248496b8462589a4b3c0390799256e01c8f5492a71b3c183494f842e484a4a1c235076924f63d5893c928301b48c5493f8e6a1daa49dcaab18f11cbe3d7872e8e47175c39143138bae0c4a49ac7b12b9524ce11c8a60921b029c486492d82de335a237c48114bd10a6340846e881310a4204491f835e34e2465c1af1d25217e0d78e08903b06bc6f140538b1a014a3bec61715b11cbe1a28b248e471bbcac94703a956444a2b2c3452a0915062bb856486271bbc49641fd81ce56f2085ca1503fa1df40854311846a1fbc3f9882d10be48a43bc83b483fb268c0fe8956854b08fc2d541fd93760a9411480d7021607f4126824b24860924188919b13de28bc0d5858f0a821f4442c83128a830934124919b145e057c18cc54b12ed0c4eb2c83ad0f5e0cc48b78a4a862326ec152822901ae0934125810b2486092418c85410b1a06b44f789d714961cbc3d7833b0dbe596443095e1040e0aac0ae83110625150618c82a503fa042c3da89d7149628e43d7833b0dbe1cd4b2c876f10ba1a9c4878702863315240fe42b38f6a4782152c37f054907f64d1824d0496042c92181fd06fe0acc33989e285670934125810b248607f41bf83892c76270a0fec2b313ae07f41524313a0da27241a8897683fb0c640fe8a41047209347f589bb05360a742c5835d0f620d7a159c313133e28441268249233628ac2c7822b0496042c92189eb035626ec339895301ae0acc4309659075a1ebc198916f14890ace085824d0492081c0ad82b286270934125810b24860c4c0d385410ce60a6405a927510c21fd43918989126a06cc97e899b25062652391c1a7049a092c0859243035606b44a189e925fa4a0c4f24541849a092c085924313c606ac4c84313937607f4189829b063309247de431382160c4c3398a148627162c126824902164bc4197805b02b625cc3e8885924e90ace978832e83fb0a944d1837f03f90a96126824b0216490c4f741ff8a4212420fec24b1fa907ee1ea8d288217293c4b3810b045608d411889351266247c1a6835106aa250c49f893b070a256a085c24d0496042c391872b06e627ba085c7ab12ce0cc41da85d70b8e042c1a6835106aa250436c89d703f626ec124824b149627243559083053a41ca0fdc8590f56292c4e486df0d56394446c410b92ce042c4ab81fd13ad042e3d5896706620ed4085885d03f624cc0ff83531196256a0ffc861101a250449d896b12860de448f894f126a15ec9a541fb9376035c1da886112ee0574103858b0b1e06bc5208a2f272a150403b8a02821721744228967066226ec126824b03f6069c1b8810b0f0227bc4ab838103fa275c18c829d1fa907f61268249233624a41a38a2f1496574c4e4410b849a092c0d3837103fe07f442c882d0f56259c13789bb054a0a8c46c85ff062628bc37286e1056609347688feb269e207408542b3870225041a389ce82170d7408582b286270934124919b10b220b40fe89bb054a1eac0ff88d90496069c1b889d713de0c4c1c08fea92cf25d44e48975149e2504126824912ce45bc4eb83331ffd25061c5894092eb0934182851f06050c5642c882d10c2035c11a9229062a081a4b8c7ab2cb24a4c49a496b849a0aac7f549678bae09342e382d32ad125064a0891f07160e344c14929849a09244944963910a30e24b0c50f0ad9257e11d964892bb00e49e24959816a0a624aacf8d05ae3fea4a8c3d5092d253636a908486bf0d7c18883132361252e7f9900705ae3e124a4c57d24dd251eafb8a40928b13445114941939a0e044e1493d8702596249cc4d52c6d24de126824b0736490a491c4cd09290ede1db892292530d3c8b7491f849a092c1cc96b68efb19cc0688d50862f1df418b4379838a0de2489c23d03d5094e129938a91971b7c0ae8805108a243c0c3952f0e0604949c148b3806a0c3ca5b95d8915314bc1f548518e1a1c543d1482f814e4a9a40cc5b5235d202e6528b810af63262401d53d25391c9e01d87268dd31ba430a4727a8ce0f42392c38b1725192e3008b3c8bab18ec27ac035124d0f1e7b390e903a63e7a1bcc24d04961d041bc43c38afa1d6a1e0d465075906160c28f010836437a0c2c41508263c22071c5e707a100ae2a8808e804f106c8564019804e061400c802b13b225644598805119a13d49c58a42804f0614013897912b2155452184d501c506160c28a0681c700ac010c7b125790066071897907860f1c9018a3102be08c4013802b004200644ac83c100e2023c0c58553100a54ac52143c181c625e41e183c7240628c40af802b004e0f0427a8a430f624b0c503863108a2) (ReplayFast.packedGroup 6 0x21ac43987bb11e616240488ddf2cc211e4a3e8dfd26ea36fc2f28c6893ff24a41ea840f1b12374c6f58e6f021227f601d8135241a0f324fdc5930b2a202c8f585790aee2e1a4fcc0f3166127de14a8490926f16542cb893723f637aa4fac55d154127ceb29800d153d27c62cb8599086e284a4f4c68b0d1a27a46f549ef8c7218ec6ef947d1b7d27b634682ec822f09c408b497b8d6a16e48de41179bee25ec4f589ed1b1223842558e0313de045c6e983b905120a546df922d1bf9045e343868b022e37aa4f7c753052237324f6cdd31c06049429189e528f221c46e1880111f60a4473749eb9252164c2cc83d5091227b24bdcdf7042208644f58d5900aa074c09281eb12520f543ca878d0b2616542cc897b16fe2e042bb8b870ed6121c4f6cc8d1bc925ee70189290f2a1e342ca826f1a36108c6f2850f090e11ec4bd876b1bfa1d3c5d349eb9c06374c6ac8055024a23fc29189e9a8f2370a4f3d5af170d27962f0803b2369276e69194431c45275e3468918939346a401d947e938710849cd455f9bee04dc2af9442937739fc6c4467d846219f24d1c2390dba26d2494c9a31376270c3ca878d0ede165410882190a3e07b449449c38b26165490d49bb9376268c2ca89289377164c2ca83a52435268e2c98cc892f7377c2ae8dea92ef2adc2bb8aae92e31d3c45d4965809e128a4abc15f0465251e4a28ccd198215ec5c64945928a2e4c2bb8b8a928b15e42be8cc681f303e460949379b1224be8e38e0292532e3c2bc8cc2816f02dc61048e18bbe380a46cc3a90b261ed439b89b690b703440f846898f524b0a310c38d07022b6a2e9c6cd0d7a17622a9c3d519490f0e3208b791ca50de607280e713290c6608a931a862f0b940c181f685db179c3a787c707a5077616882cd05ee1fea07ccc0d181d02de5b1857b1835007e05b810b003e0e84527401f803e272205bc957142a03e400f80b70936042c1bd89c9073e0e4c4d189ef046a1eac1d981ab0e56218442d880d11c20bb451c845f276a29042be81dd1c8e0f0a176c7ab0766216c470886110ae1cac2bd8257250a4b348ac91b722e230e4a02915c81f3285426680b709be007c4e48a4102160dec1cf8949134500a62058f0c803f255c49489a304521a244eb88d9063203e400f80b70936042c1bd824d05260a441d6885d10c220fc42b80290ba6154c4f78379126e28e452787cb250900a64d182d302160dec12680290496005c137827106aa25dc0ac815d025a51c4a9b8f7700ee1884471918305da56ac4c48317278524a634489d711b2255c0858399074a08d44f78a4f274a14f451748d981f2292a3acc7e327891a2607c892914950c6607c824d04920cc418c916f24820cfc4bd4319867e0c641998964863303e42a8833313b503e61a08957063203e22ebc7c127660c3418a40f982160dec12682490f5e5964ab3885d145e243c8cd80f913ad0c662eb86f90eb2152c2a7868906311d6637c82d302160934124835723361d641d28977145e1cbc4d147598d56293a33ec15f1665175e2eb85d30216093414982911fd2403c7a382df1ef619f447b886f242e1474800467d9b26402a2ebc01f2021174e1258fd28aa70aac7f4412b81a24a0200fc2d30216175c2e3812b0db20e9408582d30b8e175c09586d90ba60a4c3ac80b7003e00942e785530cfa236405b467d89c219f246cc10b06f629049378947142a13740fd455382561d6418cc10b06f626ec4ab8a4b1406035caac87af06824e545208077063104ae3ac855302551d6e2bd89c28aa7007c12480170aa61c642aa8717011e09d23acc10b0eb6133450a85490eb11d6e26682d3016e042c2eb801f0b8e00942e985cf0db219f450a84cd02161d6694386899406290426a89568cfb1d7c98385390a22146c2a38209041a102c2b884c5245611da2ffc22903b502de4ab80b71446251450184d30a8e29022d9d3e3231a45d218ac61f277601fa05bc0b70257290408580b986f651d205bc9e51446279c52789a3137619f42c880b7017228e41bc89ef0e5606ac4ab89a3045226ec33e859102160dec12682490f5625c44308859280623640ad86db062a0cbc4eb40b992ae268c11489bb01ae042c1bd85c70ba606b439487ab12e216cc42c815b11b21b6c18a89a713ad02de4e48a4f12ae268c11489bb0cfa1644497810b06f60e9c1bc87ab12e228e4952886110b2216c394857b016e02e44068857112620b447088d90eb21d6c0959159250a4ab48fe85ff0d125a624f3ca2313ca268c085839b074227bc4e481ab0a96255c4d18229137619f4085837b12ee0cfc1e08f0f10c21fd4449940311a64ab40af815d00ee188a4f2c10b074a0e7c4dd854b12ee255c52789c901ae1eac19f939500ee151c50149e3818e119c24849e180d63c7a4efc99103d527664d581ea93ab36d423b86510ee1274e11d923503d1274646a88632cc9204e0288812939f408c16f8fea939b039c01649cb8402062a4c9d2c71325271e1d0963a938b06ec4af49c3835a47d445a93489383173c304860700de00b24dfc7990f161c8243dc3a503e1188e43d95d88c43188c2d68620936f182cb2f49b5868257749d5401980324dfa4d9c019281126c600c95c8935f00646b342038032080a26bc01909ad208e00c8822935b006464349ab80324be2312c0190c49)) (q (ReplayFast.packedGroup 6 0x157e02982111b12147428f8df71cc61084a218035273621c470884cf8fbe501a18ccc230dfe380a10fc053022e1e343cd851f0e41084602981170f1a1e6c0928319099e087c10885110e41087e08b8dc712520f5420781250632133ca3c803300e2014c6fb821f0fb61f7c3fe887113b6041c16b8132843f00cc03f8e5d12c908460928211043e01c408b81a50b26165c2ac44cf8422087c0388117034a014c10c8e3b0abe146c72c4319824a084410f8071022e06942788219022e014c09b82af849e09d210cc053022e24a43c685930b2e1e6c39093890ab1014e08b8929043e164c10882190b2a166402983d50a3a09cc0d28865055e1234240848703d60c6426785bb191a39ec6b7855d1411133e18c821900a614741088929055e12340f584870902219413989f11a6234d468884cf1a750c66029851d12520abc243848110ca27c46cf8da3063236922ddc21900a614741088929055e12340f58487090221944f88117030638c47198d611c6a133e0e988b6855f09cc029851d022e0abc2dd84cf1a9516ee432811700a6146c28e8273055e1e5434585bb0b2624a41ea85970422087c0d285590df2180446d89090fd624644838da328fa33fc23d8d8d1aa647046d2491990ca1a2c2c9892900a60f542cb8211043e147408b8273034a156437c8d3528fa260c6904907822e24a40c18e3328fa33fc23d8e191ac2470471a47959c8628846d945bb855e09cc029851d0a36045c4e184cf0e9e390c0c18db2899f36c40c18e3e855f014c28d878d0f2a1dac4328211043e147408b8273034a143c49483d50b2608642ca859902ca07ac2448483099e0abc3a785bb15423a52267c0531252086428e82110b26087c08b8273034a16540b281eb0906122443283d50b322cec5a68b471646133c50348658422087c029851d022e09cc0d2850f0a3624a41ea89f10f2a1e342cb85991cda36a471d8d3f03062194483876b16762d041f38b22920f014c28e850f1b52045c71d82731a7e060c108821f034a24a410c848d090e07ac6ba8e8b03a603cc52a486580a614742878da9022e38ec1398d3f0306146c7528211043e06944948593043216543a2874f02ca3a8424681ea8c03014c28d878d0f2a19643b5851d12520f544f881170b2e16542cc855d19be327c67983e71c6239e46cf82e50d160a5c452891886330864029851d042224a424681eb137622da157c0531252120c244851b07aa164c2ca85991d2e27d47434269a31a227473240539ba609a41368053062a09a449789e90bce164c0cd8597089e156437c8a111b720abc35988db05c637f41498dcc855f180412189e90bce0eec49489011212205c43789ef11860f2c6fe8d590822122c6f2426980a6147c7018a03062a014c2898a110b26165c2f38a15049e37ac4f48d1b04d2014401a89072856468c433887110da1be441987df11be501c43295f102f60abc3a985591b86373422482f51bca0c640798d58942b36e42f38a03062a28444f48d1b082a00d4483939b2346219c19e88369407280c68d831505b20b8c2f382d300a628442c9859900a2105401a8907285621c43ef940702f6370c6e683191ab203cc6f2844909d9280e029892f8a3e380a18ac1171b8d014e50881171252280c29194791ba6014c2278d89007624bc50a8e431c42179c34688ff062a0bb46b084111c7e122c71a4a159b12380ca3c8dc32352219c41981071435014e6e9821f022e280c2919479142208440d28a1500a636546d98d910bce1a3416c91b505da21b46d888df0d6a1d4c6cb4865867a501a029d47909e2045c49485930b2a16644328d251c86388420a85e723521a3447f82df020e27f4927831510ce21c443682ed1ac2112441988df1c7e121471a86b500a638cc24e857d19b52196a3c886505ca0b5c7144865a8f2164c2cb859510ca0404083850d1a4638a434384150306179c8d491f710da072446f93ef02c9219650e88650fee219c09991a91443060c6a64a1d9a4638a40c189c890cb20cc4328a1b8d1a286c94d48659a9a10540c188649437179c8d489c910da0cf49d64a039406374c01d8d88942b285401d80351a2928566cc80331a59280e6e98a1114061c5c28885930b2e37ac6c48109143615640bd81330ffa21b450a83cc9437045c6e3840f089e0f3468d887103064c0a501c7170a2227c41698a1b0892099c5014a1b843e164c2cb821114334a5c2ac4a158822285250bcdeb286a362250ac54f0b2616642768de4942327c46ec4a0d80762196a3f886493f700fc0ac49c39a9a1d3c6a544a3a90211e208bc263022d0c561e5886d11be21c440082df0d1a23ec35a81c90e8a27ea134c4a31a3610546e941178b26165c08b831513861c6413449c39a3636e418a81170b26165c28d87190ab2374c0bd8a0d138637da506cdd31b72346c5068dd9082a4e6a506c5970b32284a504c1d315c1281e2ae8e7a862b045c38c831493ff17849104315862a282408b82ff05a614444ff431584e236e46fb892907aa103c13784ab1ba617841e58a0710e221a468d830d0fbe1f0401a804f062928261388df71b7224a41ea840f022e087c3cd82fd0a9e09bc1ab830d065e1a64908937d1ba6281e1e588672b5a346a501c92907aa103c2ca85991b7236246e98deb1bb23794121803b0772042402c83cd10ce) (q (ReplayFast.packedGroup 6 0x108479d4d9f9b3e3ea476384151f55367e6cf842108263b0a6cfcec108363e9a6cccef9218a106c85b4d978de61bbc2ec4d9589ae208c2b94d918a761bda6c6c6510b2d36262e886f69aeb1eb46504d6fa00240346b3c41320053586a109471084254da3b3c5fb0b251d863b087670b2d1c46388871d0b2d35663508742974f2e9c6ac8f0308223c026acc419083e4352621cf6b18863d926a9cef3213a105484f4d519de6107c84e453580d614d26a6c0a901d12f0e5e1833915e9352e20e909c9a5b34b47b34d279b9e349c2108e4c9a7f08f4aa185589a77493409a4d3982e2527a69acf3321fe3c4c2098f20893f3b9c69a849f1dd134d620984151ddd34c69e988e69a5357a4b154d219a423c246948f049a433484871841921d534866948d209a5b43a48728f9f144e439a694c41708463c0a692d0a71de6108c8514d238dce1c82634c1910332088a0c2c18518d24352690c41b21c1346e7b78f609a2b18544c54d1186722a3267fc6f7120d33ce12780010f2a0c9448385d899cb1ecc3b64cdf8a7a0faa66bcee120aa108c8334cc7842a330e10681ec99331e443c387209913548c6448ed3084640ba644c41d083e3b7a523ca471f091f7620d87dc990f0aec0164c7982f2088a634d0e308423c0a621c4211d693036361830a979b17c424393d8974f4384782841521b11806373860097430af41824b9b891613a25c5cfd5203a405c7f5901b2d5645dca4b4b7f8066389a5bcc533080d2d1e2f08e889683407c2108ed0967b178471b931c966712248cf44f7809e17f427b4b258326067c1114aef85ca408a570caef068a2f3256dc61104c12b667ab86ff1eb52b464d58222956f04540164aaf80ba54e2555c3d5146d2a5e7ac85dd1ead28a67f190491eae416c514906095171294165816f148529864c5876a94bf0ea415d886500592966545833b154d295619d8c2294a702bc1114a51904615c2527c0b30059293614086569497135c2b64a49823205e2523c2e520ad03fea9a95a701fd291619c8c429487136419686050c6529063aa8753225528fe3cb8572947b4f143898c3894770b4c1664a39a73238f251bc549191928d61b3836b053128ce3ca82cc9463301ca2f8c16945f15ac516c65108f128ae3aa85ae8aa7154c5158ce509a22b42515c4d52b7d154e5548c8f09a6154a514c03728c5289e08481d3006e09a43fb8134944b1a2c14b4a23806e22ea4f9d17b24fa47ea46bc5e30c720ef42ae868b11ae16f444288a313e528864118467016528762cb876b07520e9a50dd05103a63d4250bcf472016074c7bd4a1588ce15ba508c57d0aee2dfa504c1c1140f06f401649eb8b6e1aa430d45358a6a4c2a0cbc043031e065c43289eb01a6077c3854a03815e11da4fec16f024527e610692b493a32744a7349f581ca13b24e7c9cf1ef927c61a495c493df14049cc49eb803e2194021813901a527a62cb805321f522a621888a893c301a4032822293bf08548f891510d0213224edc5df2839270e01a89f8937700dc0e991a4936f179c930499f85be4a6a47dc8fb241a038a4c8d3f7069e46aa4c7c17102a62b3a4b2c0ad044511d61a3899e88e711d423986510ae124de11189ab1231014e02989e0925f014c4db492980a6277a428c05310a11a7e029869e9233014ca64490780a65032330c0530cc1240e029945291d3014c70f48e180a6526a45bc0532cb92196029957c8d37014c34d484380a657423edc0532b311e8e02996728f37014ca53479580a64b923c6c05326d51dd602989908e17014c8dc461180a61842370c0530ee91806029898e8b77014c385459980a6210a088c0530221165e02987a28447014c111411b80a61a6c08d459580a6077ca6445938bbe240c359455f806e3dea295c03301e6583a029c0531be113ce2dc8458899f13cc370852a80f703cc03d44ab8bce16ea18cc4490ab10c563458cac843f041c4fe4219877a46ea108d4df2bb1073e3a88926826f004499641178666296202ac03f011a1672029c1370a3e04dc10f805300aa05ec6fb85930b2e238428e85130ab2103c08b83151ba637ac701868b1735045e08b8dc700aa05ec2c98137043e165c2ac840f0a3a014c6fb88e109560d0c30f88e910de0f2c6e9413780aa05ec09b821928f213c4029879b022e1e3439083151bee24dc1838318826f01546c483150306146c09b833d1a36073c6e980531bee279443492bb1bb104de28d831500a637dc09b80551b12060c6e989e510ce459caec8dd9039e346a02ac21100a637dc08b8dc71ba6146c70189eb13d2356402a81d32d520b9472d8908842308440298df70bc2157c01d8d1b2932133c70e8dd908260f2c9288594899f014c6fb85e1081e133c1e5455f80a637dc2f08211236a21b446f85991a3638746ec84130b2a04dc28f855e8b2b045c6e380531bee1e342c9879b0b2a1c8470186ff13d232746518577229d16ee16f924e8b33103c0298df70bc246d41088d1b099e0494747855f822e371c1088d1b00a637dc2f091b510d21f04438880110ce459c255861f0dfe073c7018dd90a22576419b8a16899f045c6e3840f10d21f040298df70bc212ac6c4861f0dfe24ba108c053042236246fb81170a3a157c7168421288600d49cd8871099e38122afc0530422362428e8df70956157c37f89111ba5) (ReplayFast.packedGroup 6 0x47a42054c919926325c2bb8c909be337c41438d0ea4031fec6b54c09a74e595460451c798c60e046684e5b8742471a72cc9071c9103e607c8e5a983753dc0164b639cb23fca2c4d0151faa404c7de8589202d1c963928b5f071a304a3adcb6318361d6c61051fd863a0d9c11142dda0660b747f651f79fae0ac481351f5921221bc1e59012939f55944e7472587121c928f8d0690e9e418210fcf491fd63df4809821f203947ae15c95d4a3d3482449751e78ec61d746ec51e1958a1ee448351cf87f211842ec4fb384263eca8e3c6732c7546ee9388a629c071e6470151b98b7e4962414c2cf105223828d8cad51a0a134c6744f6f82323dba8d2c75520c945960ea9164a3171d74308892aa3131e743c78720a30354047f3421f83a6087a8becf83209a0b7c7f84c05804230128bbd27d22f545d6ad486991d1f047408c8e8f059545c66c68476a2cb1d542c25163a9460e9a8aec7b30e41456641488429b1b19346c6513fa27e33228a7d3fb08ed06260968188a27f2acc2698cb0a273080c4df512b85ba3fca890c3452ad51e7e26284c3041a086c3cf511387561bac48351078b7e507a882c7b31a4530d62588c35297543fe3d9876e9bb30eac6ec4f6da1d23db40e88faea1fb0dac87dd43105a13a5e01c8e96a1c7008465050d9a1b238f2870d4551a1e38f286fc7990f261a944cd50d99a1e51ea325c107012a18ec32545078a0e292a70bc0951c2d435610781e8a18b1b0c6578490a16f2e5c53984d3175142b64cd84c8a13b1e443c98614a11f17c424093d8a10f2e3c664953119a13ea63d78fa8a107365c4d45073971e0e346684da78ba2369a836cfed1efe0b6c8094fb3841607a25d2c59b174938460cd8e1093d7177c4f549c3883e270a03dc41f00f53ea61a29550935b042c4d64589882216224edc03b13b534e6a898d3891f700ec47d41dd8d32077278bc039291d269637a89a498571cec6154e9b8d423c5a116c22d2301285634c8e9a8387070c50a49f182da27c2760c6a11d812f362208bcc9f4f022c0428fa3803e00b2308c24f0c2108a611492fe988b00cc6224b31806a2cc204dc2450135265eaaf89969f431fec8fd434986924a72129c4d504a5291e523900683b72ffc6428c8316f62c6463e822703b53e6e7cd838b071a2d8a7cfc2dd1fed3e76195955f107938b67168249064d20ee3dd94268cbb20ec32e4f9b975a0e246104f93864e0cb41268d969353557c4d44d4b867e2c8261fc3332b192e466a58b9114aa2faa5c8c341187e549c5c84d4b99960d046074c4d9a96429a585cc4d15fe0ccc5854c4d86720cfc5f64b05a75e0ccc19f8b04969b2d3419c8c4c8a0b1814303855902e214dc28289c09d4f3a9c1114f6f823a088a7b2d5b12bd53cfe84e90a30822427a615c2bd06e52dce5b9943b07122fe25b9d43b16e50e165ff8c8318a632141c28c2a9e770aec1b84c2f8f564b249024b99985e32925abcb57255a2e62799cdf7061131761bf8c5c8a1332ac5c2850918b53c9e05682849e432d741c68c089e3f3c9c8828421224136e66dc85969e3b08c4593c38b164d3c6e7f9904f20863f7415890189e2f0da41654f138ab2144c9014f0f86d20bbc4704f058f261dc2781c13f02a200b277cc15f25613bbe41691fc99db004c6b5413b829604ec016495386020bdc4a98cec9dd310648124cc58bca331432f461180021842773cacf02a63b0a763c92f1bd5327e2ef84f69423106c76c480b901628445c38579193d3b16411856e947f085c51f4ec3842602cc41e4ec186de04741684eb586ee06f451983729d630eac41e802d044604741974ea79046280a752c15d12d531e63858c789d4315e463f4b3d967a3d1a74bc03b1e6d3a5637886149d2733d4afc4e8f8752088a40dc5fd10364eca745d0871d133a24211841f21613a2677a841d1df93a1e28d84509cff0bdc7424e7b815e208c23c4e7988463b52739c41708323b7a737c49507c50c5e01983169cdb120ca5245898c82027424e917d0b11399676584191fb1398e43891a89cb70fcc607464b8776192a72cc68d20ad394624e84dba80a5a9426d4e4da46e30125bcc05316f2088a723d08b080a527c9c64b29880a101c2df8b289c8714741854e3f98fe32145bd857d1c7749bc63f4e398c422ba271bc52f0a1938d603789aa986730cc590833b160938ce350830498670ce41a28c32963b2c8c56e8257163938c60108c7e986f57d461b4e2d9b2e0caa714cd97255136c66d88aa29bfb37f460f4e239b2e0cba6d4c8431b51305e5de8bef182e059c60c4e218bce580c8354e1f8bd61d7c45b4ba58a5215f42bb8ba49c3b1cec39f89ae9c33050c0164e038f22380a708c137281d382659294be9c0b3e5c8608f61217e289c86149538646254a701c6571b2d37f65a4812d175137de9ee85229be31d04a7c488f8e0654cc447903c9b67210c9a841db825a076a62bc463098d30be62b8c2f1b6630126f5c0530815379601180e89bc73a9c1664ddf8a9a153c1ab4dd99b2e165a6e9d0111fd20b7c7bd4dcd82d601ba6e3c3492551370e091802c9b7f191c39d85d89b7338e437885d89b6b15f45af4db19b6229fa1cbc6df066e0e5a53ed53728421074a9f4a5794ae0ce453e4db3870a328a6d8ca6d1552296c9678aa69b531a6c2914da58e7e17626d1cf3f1d62)))) (q (q (ReplayFast.packedGroup 6 0x4064a01d40327fd50361619242a1374dcc6a1909aa74f5214828535d899203946b5531187f226c2272c6690ce619bc149810b09ca1b5435f93110a960d5c8f3899b1cd14c4635f86d509de13ac9d38dde87070e0c1be8b708aff1e2c2bf4ee780424d72272c67304de0a4c13884e5081e3b9c2d385a50a721dbc3c987970e6e1cd4a0684e92822148c9888ee7052a0a4c137827109ca169c2d2876f0f2e152ca0683570e6e4f4c12f9581280d504608d84b90e1150361498ee70b4a1dbc39b84e504e219cc1378295281658a4a03cb4120253b9e272840f0ce613ba474cf6f11d11396339866f05160a4c2728ee70ff6490c9c88737042a07046b594070b4a1dbaa03c10b09de13ac2a7843106ae132c161899a84bf042c0f89155229a054c9c6825f126d0e0e1c18c6299db33b47534ee789ca09c4339829302160a2c14a80e1280e169c2d285470a9614e43b793d306ae1e4c3cb87350e62098c30a8c0709d212e4258811b24420cbc7738b8b28130e245bd540789ca13341498331280e148c8bd89cf27fd501e14980e109ca09c42668673066204940ce826309de10c429d8d150f4a00849ff8b2b197219f4a01c37d004231ba9ffc021183d05661988159005e2dcc8098cf5236a3ef480f8ed123d756b44334b7380422dca272d1eb0ce60a4c14587fb24864e4439b961905e208546b5876f2806148c3c585a50a7614bc27251eb85264ffc352c73101c21a948f58f328d4b144c17886a4a7ff19cc9ff85471901500ea378308a7ff0a4c08589b10ce613bc14980e104e210c41318d150f161852070c78901c131861be8c60a49707447c546e5988e313c3728cf6a257492c944510b89be456274ac3fd1d29440e30889b0a13744ac80c508d82be47149a645759da23c8c7de901f0aea404a158d10b2206426c158908c8a3314641c853fb81e6345a9f9cb7b06fe314a9f7c5a52c2a52729e9c10b0cde4f464c5876ea45b3b4480f922d1f79456e99d915b26171a849b44d15821619bc68a50899de23bb6776906108424222884c22306de4882880c83d065d34563b787931a293dce0e88f72a1bb0dcc1b887872b8531466848c5116a24c2c56a5099812a270a795c0211a09368e0ea81d71b453c8e7a480f320313bc678390dd084243c2457c8af26993bb67958ef11e0e3bb41588f22a1134264844910905624402638d1a729452fe65fc838b06fa31c29ddc1bb0add06c623e81b0a75f07c49128d42a75b3e7c80e53a99f160b9c834531d99ea4c729d3c99b23cd259e7a48fd52026259c01c93f2a3234644aec53a58d7e1d7449789b0a73f3d3c9f18f428b13162480c53938612148c7d08f329fb70f344338871231a1fb47ed8f4f1ea63d54b558f429fb74f1406080971fb54e160f989cea70700e47a8512ba256415a7cfcf9f20c94e063c887990f3a36e2501c64914053a3e74782cc9d4f192425a8ea6a6ff40747be81d31e914dce80c905705ce3e121c7d1b12a160e3c85b4e3fa41a38fa9b5c0b106da0a129aed61f171904e609c923095fb308c1a28afca35b46b432f535785aa370298dc14925574c6c4e94e919a6e10847484f09842a088476346b79926006c00e86b69dcb3c2477292ab1e014d2628f8772a6634d24998535383a64662625c3330682312a998c39f26614d2e0b4806ea693051c98d53379b2e4a72998c14713a54cb61bc89f8a397472c2d753279f361354534531b8196031461fc1692461259661f931a815302a44b2531b98460cec5f44ee9a6363ba4769531b8822107c76a5311822a2382614c6ff0bbe0c5a2e6c40b1bd6006c0e34117822e295a1e2c405080e17246144027804e0f142e6530d80ee35e2985c7af2cd138d68aa81ef229a38d2981c7251aa52c2ea3a8b0aa5ff00740748f6ea1a7131c90980e70815433603b8237239a5392417c47f105d432e0108ccca1634334869875321951d0e1b687429e4311fc6c691de82eb05d47904ec38436586c7614e339c6649726a5d5911a96308a790c0e72b813bd68f48f20804f42c40138ef4a5fb00e493cc63b0f912b7656e8b8113a22e128d6d1ad07a1250e4a1927925ad4b3e10d8ec296974b3c19f8b4aa5f3332c666893313694b96aff8ccaa59f308c1a28afe96970d045a552cd877e042462252cb85ce2c5a964c14103be014c0164b478a26144418581f290330f4440c8b46a58f034493d4cfd8af633f2960c0351d9d321eb0c8c8706e54af6b0c837305760ddc0168213042a01ba95dd4172ac54ad635f86d10bb14ac606580c513514abe43280d2a5533fb416c9032a54f3b8c16c8ecca5370a04ae64e399c72034a943c2810bb149761829411061504fe09f86e0a47f1eb491f925c9c73029c1418656962f1d4445d46218c4238e41bf8b168e87194c3a15259a1164962941cf6f059949ce30384caa4e3165c3cd8684a4cb365c1965259a2321014a4f860f065914d61948535064d493e2cb892f0ded49366cb8328a19f17842f290ce941b041c50652459ede0b4235bc1c700a51ac635b85b10d611fe63fc81309c33055c70c522d8bfa2442910cf6f059d48763fd91dea427266c2614cff958a441c29d86c319fd48467ac81d11f1930861da87af1a052fe65fc8381184131961be838b18c9458e9cc9162a41b32141c68b7aa40b31941bf8b92a3d30e2c1c48b869927) (q (ReplayFast.packedGroup 6 0x208c0f8815302821f9c646817512cf4d8c01648239dea36c47a4901901e63b92278c82309e21394138815901f209bc14982952816259c78c8adc92cf426471f482386a213c62728da704e2056407c826f05260a5432c833104c613c40f8814906ae15648cd93af044a38c478c8c85199e2c9c5ff44f189ca0cc48434159904603e427684f1052a0a4c0ac940b08fa19c426684e504de042c145826304e20d444b389b313363a542ac496785a60cc43618c2b15963ccc178851321c642240b294072bd627445bb4823868e13c2403c5590a260ffc29b4695a70a148a278c4e50f720564335867101f20a4c08584ed09e20d5c6cb826304e21a54341861507fa156234ac10b13661a542ac475b826e102a34ac3ab2336555425b879489e303e427684e50f720564266826f05260a2c14a8331069a1664278827123721a0c34a875b033a14fc0d08b730a460ea43fd94108eb71a0c08581851a4e06540ce853f0342100425c80490a46088c411811a8d2b10343fd8021173113c614981590b320a2c08580f9069a13b427287b904de09c44d98acb081a13c434a8693242a5604356c1851a4e1a922ccc14910b513c62668331033a148c27881f3139e308cb1b875a881b3bd4405901c82b313bc07cc29502b203e413786ad05261034179940b0ce21394145826304e211442cc857488db075c23646ad881a0a541498159281619c413780f90a761394145826304e20d1c228857527260bc42cccb750922042c61587fb176a473c6954159881a1394149829506620562236c80715d11036149810b04de03e42a7835708da19c43358d9704e2114427287b907560a54248840d237236cc25e8598881b0a5423680f909220a4c085826f0a9e0d5c338866b1b2e09c4228826309ca1ee4186853b081e0a2c32c87e7081a216c8aa8141065e1ab48e793af044a542c9b38b2723611ab61d588c70f2a12f4414440d892211443dc83ab02161034a85857507f212f42cb8dbf279a2fea206c7b90756042c1c791cf097a10346d4438fa3624d9c1c786ab2045103609b83ab0216172c20684bd0b2e36fcac086ad245a404a3f3c3310fce07247a88fdd20520254a0f47e7a0321a3e0108f9a88db03e4137854f04e2098c2728357061a0a2c14982950662369c9a884510a9e103c0858659210e07240f88153028211b466787e7012200b41fd91b12a1624cc593446da0321a3c86540f9881e1394137829302160a2c14a865906621334131827101f211f42a7853b086211b41a3940b12ce01249c986a70a221b0c4d980211e564274af6810b0ada4af4af58c2f0e5233ea4b3d40b0ce2042c2898157149e26cc84e810b0ada4af44b34a4f8216172c6158a4b12cf0084af58f2b203a33ec2bd896688db03e426e84e50f72377c1d5846d22b24d42236c29505160a4c085826f04c603e423e853b1bbe19ac3388d9703fa10c42a784cd271211b48aa914d103e054c0a0806f0412293a236c4e50cb20cc4af68f2b00424ffc5938d0283fb144c4f98049259e0cba07cc4e505260a5419880f902b3502c84340f9852a0a4c13784e509d614ec2a78da704c61334085833126a2377c1d580f9009207c4291824127fe273c18e89f303fa3a9a07cc29505260a2c13784e504e213ac6ef83ab1b4e098c266810b0cb20cc40ac831d1a8604540fe87fb08da33b411280f88d1f0e2c9ff40f9a19603e40108b27199511b60859087229a054c60d415989d6144c6ef83ab061a369c9a884310a9e133408583310d1e12d44d0815922aa054c0a0832f005a1b6c23680f900424be20acc24112320444009920102b11a3e5c5872522aa4534347832e975b00846074ba38f5e1ea4684480797662e8c4038bac939b03944e6481f9c6a054c0f846a5920e58542cb44e589ca152413886730d4a13bc1378c8919011a962a684e58ce609bc149810b09ca1a9436a8763103e3a4497d93070a96083c29c8271274a3c345ff8b1919062dec3978c7a9d23207c35287630526042c36a84e50ce60a2c14a8e911fb60d5c1d593a526f215627edc6d526223f6a748c29302161a943b184e50ce609bc1388f0d274a373c78c8e909fb70d347ed909920320e0e1c18c06a623052443d4b6f86fa2dba7edd243272206f450a481f8d4a1d8c36a84e504de0a4c085854f06ae0eac13893a508a11a96272867304de0a2c149829504c609c435292fb0a8e4c1c1049227103e58a4b02481fa7e615d2352c6a5103e3c6e3399098903f1a9440f835104e213941378293052a2b76a058c8915ba40647a881d720a11a9640f834704e2139413784511e3614ec339829302160a2c9c982f124861a944d883f9227d3c6e13884e504de114440f834705260a2c29d82d30ce6042c9c9851305e2490c78d86a5262244aa40fc27109ca19cc1378331103e3f6c84ccf1919013f6e3398e31991238c240fc27104c61394339826f05160a4c14a8331081e377c40f913f0ce6406484c81c910f6144c89590291ea200e47ed509996e61fec9d3802107122e3240fc30d08a2103c2bf867302160fe44d8940d282e333c84c81c9229a555c2638d6b01221f9e60886ad283e3efc8178f4b1da63f5c9d98031103e1f9ca5a902ca83f33d41e5886710e2459c3f692dd283b3d5c75993b31e81426660895810d5b408c7a486ad20263f5484c8ed0a82f) (ReplayFast.packedGroup 6 0x26cc6ca8c2b16ea40744058ba517523afc2118fa49e130834784506f80f60a4c5888f351dce0a541989051078e3e7e0108ba89623153403d83d516213ad61fc8683098536460db80b296232c443dc828b052601ec2f895cf0cea369c7738d911d6a3e7c7edc9cf18213e7e62f82ca9b233b9c03d85f1162219d43238da72b9e1ee423782930612317c6c884cd227e36cc26383f70442493a6c8cb110f7201ec2f8867505263b9c1848c5f052a369c883846f1f3e0ea46c889069f3f10f40f893dd16ea3caa773c51d00f53ad632383a923263ad462fc3ab063e241a588c2930afe038413882630cd219cc00f807b0be210f421586150bb22c4489f84c90986085407291dd08ed2c46149867300f6147421e9373182201ec21e86730a3a0a4c33485f1003e09c4070857f04c610ac30a85d9052a07c41458331061230ac88882bf07ba330c8958ee71e552a56630837d23aa317c5888c1515293cf626384c50d06102a351c6a302423bc262ecc5d180d3cd624384ee9e574dcc6964f27955e023a78accc701a53c069938ef49de327344cd84c69ddb543c0f54b9789a22e5a772c4c3098a0194abb4ea3aa6e54fc21194709d233d4401b8f849ccb1ed49e84e359cca3f721e3cadd078d38c6539838d15a9385e1bc84c89bd7075c7174db3803e369c9ed9213227d36c61b383a69b531edc9484da383ca07843854d818b4a1ee267accf52066177c817416796aa2da45cf8167172d349e6f681d31b0927fe2fe89fe9a2b0c7c1b4859699872734264442590fe1092648cae5173e20ac5d74c5d950e135460f4c5787520b22628c4390ab2137c5374c47805a273462b4ac98c164f92547c7632749044e0898b5a94f729ec5478ac102ce2b22621c4bd092103e607c841d083e3cd2617c5230a7227ca5fcc6690cde365c8f38d14826320040984bf58a724ce25d9c20d0b552e664d08eb09717078c9644b61a29a2d5e8aa806e85630b0c158446d8ea611b23cfce3d0f3d2ba603380e895bb07540eb8f3c95af1d743b188b6949f13244ef8cc28ff34d2c016407f8ff201fa4f3ccfd1a0d24de11e93408e9b08f40f792251e4d1bde01a803b1d75150622985408d830314356c0cb005913c63ae87630d82440a09fc24f000204fa089c0432ac61674089837089cb2fd41bf8b5c85632ed4880421f9b0213aa0fed3751c460d5a03dc295052601ec0fe828b04de1394138821f09e2501c1a38c8928160b4c2a585390a920cc4266847d09be0ac4353851f05e61c2420783e5080a101c2e5801d16ea1fec2868eed1b4631443a69465076a21844498b57188e1282158c2d306624e4c28982f11dda0ac47ab81d728ca2ebc05286a58ea62ec2158cc510ea60ac42108ee289e30a54149828b04de139403d8271043e07f4131834709e2502c83944f19b4e14e42a491070dee103cb0281851a4e16942d384e91bd6241c35284b1158a3b042788513272507f60fe807b047a0a5414981ef036e07c48a6854b021645542a483570756054c49b85130f1a0a2c13784e504e2087c13189a10d5a19c43358d97065e4fbc64446ada29a455411e878d2612369c6b593af238e13c66218ef1168213c478041fd80f615242a58357051609bc2728271043e0a4c085829504c61ab4338866b1b2e279c5ad891103f91d6e3ad8b60922348549a841fd8a9614e42078709191211f426f81fd1222101a4f3c3ab0a9614e42a4840f021658140c285a508fa137cb0a81fd080e36cc48846ad8d5a30423adc82b15ad1ab62a48da726a2441c2a58539081e1ab45ad87090ff61d6c20591fb122304dc29146ad8756103cb0281850b4a169c27494ef09721d6c884831f0d5922e618e831f2212253c111475b881e35848cd875a843f087c03d84e505260a542a388b9281608f48a691550f1a302245cc21f00f6151c27285749047279c1c68c5c8fcf0ea45ad457599520e345c1421f84e20a54149826f04c6087c2ba46af8a9610362a48356843f09c41498dc900f6139414a85490b4a103428f86af26a20b4c179821e8d5f442c6d3440d852609bc03d854b0a72151c2a4828b052a098c206830d06ae4e4c28982f1190211f45c544f1806241bc840909721ae436c0278e16881b3d2480f8fbd20263b449d98ea3263901ee137827109e2322403d40f99e2a108c887407b81f215341a7835309ca0a2c149829500f63bd460496b722b607c203dc0f906a609bc13884f10a9a301c37c84e50526042c14a9019191a1c6429e90990fce408c2fb85b70b5a26cc8fa8acb0d5e3d24085840d26c6407442d814102a600b4648874b024a012c8098ed10cfa01ea278c0f906aa0d3c1a9827109ca09bc145829306621334411840f09de501c38c853d117207cc291915b09e2532a45cc8b9024a216c2918b5b0ff60dcc1b8873b037a143245cd3ff1f3e22e43fd96b71f3629a40b287b124c522e60108bf89047133407c83310a9a438a3f3d01f2026244476844f1826e172c45c870882b314ec92440f989ca09bc149828b052a0cc407c815904e213c4a058263191215d4b118b750ff6202c1f944f1852613c407c82710fce0d5c2cc815909ca09bc14a8c891dea4064646840d8922117c20647e789e219c407c84e504c60d343f38e85233615623f3c4e5069a098c18684f102b203e4137829305160a542ac8c890216))) (q (ReplayFast.packedGroup 6 0x7c5a58af707560ac402a862b13660b0c5ad8829203a2b2c5d242b18cd619c46cb807b1e22045433987b9052a0a2c4638967136618a4315825b011610e4158496787560454161882902a6259a463c3ab0516137422588290c56231c4d941598a8e05625bec0cf0091056603d8b7d010619cc00f828b052a1ee40ac808b089e10e413282b115ee3ffc0f88b9796b63e6c3fd8ba507e50ac6338866b0756420c6cb81c1065a0ca401194a913664b3c41486150f26494a0acc2950092020c33987b900f62a546118b7d0ce219ac00f81590c5210dc13389b303e2070457b93ff1ffe3d1c5b28a6901e6074475e41c18756420c6cb82b1004652a4414832882b30a54145867303b6114413a862b02b226cc391927f036e07045ad8b87a046407c37f8ffe96fb01ec2668a950b1316249ff4b37a1463d8485f90c31bd64302588d2cf06552c3616682cb023a489a577c071055d020e02b80829073099413395288dc33d4482780392c0d14a696789a681071b8404181550a511b86185808380ae020a044c24f00021b82041c529010630440448da71072450c6a1828b0ff62cbc2a3921b201514b62968c22907320e42944add98260e045fb4a95952a2a6c5778f7c95370b8c1708f8e952b3ffc09cd01105ce3dea044c0570271020e00f8295029208ec955923926e20224041802c828b1e249c041398a52304400f914302720234955828b052a4bd40a241398a5204e45978ccf05164bd426692fb182214ec54a8ffe928b0a5428e887a8273151c09c4145828a08ec6a1933b0e4606dc0f74139827230422c4cc231696274458041398d2a13ac8a1852905164bd400f89311a861a749b08f11075604548bd9161052a112c22482750646162411d8145027233b44e68d908d2b401c82b82e32031162614592f5165e500c7ff45298a8e14a42c48695161a1c947ff46958a8e14a456e89451536450c00f86950b1219a43378a490586280c586c54f0b122cba524cd970bb2266c314825b07f218524a2cadd0a8e14a48a1854f0b1229246d38d4305161fec392901d128a2d2c7ff4a498d2a151c294858915ba450c02a862b0a9e007c4d882c3165e280eac08ffe8d2b16242a3852905162b742a78af714923ffc54d8b0d099a56043fd86950be2110c2158db3244e280c2228ee504e92c362a3852915ba16241458a49148e10f434a4a49a286153c57b813726c2167452494cb00aa1fec8a28013042a35ac13a8b0d099a44fc21b84c4961b11248034add8b12304254dc4eb227e291a524d4cb2676489c6d345898a8e14a41858305022a14745248a9b056a153c0ab828b0b122b747b28ffe95bb188480f90230dfe333a2c4cda7003e18bc21b844904ce266456e93db0c42162254dc5471492153c54d4aeb986e401a54dcc37210d29262a3852906160c1408a801f0cd219bc1458295149256e46cb89b1134e18ac109821b0872112c7d380b30a2642b48954a498a8e14a4185851d060a0454169801f248e51dc2a781570a761e2c3c78c370482292421c844b1535292656e840f0e8a007c0ed827509d6273410f8a4904ba26c434390011d264042524ca491d4d2b7600f843708922a6e661913f200d29ae0b688b19b2e269a310c62116ed202613391188c430d14310475b84b60cb2315c62904b609d2296c34515d50f0e1a28b0083b711449fb827480af01ec14980570d46015c149829500f617c479a91d103e1015e29485490a52152c7738f3504e2015c335867300f6121c240852905160a4c14a801f0be209bc1f085390a1e076c1ab82631b2e4b3c197852d1e560f0c9bf8b5d170a2e1c5be95d314d914b6339801f16b63bd416182c11de214b48868389192114b69b9905118462b743ad41db80f617c414a8293051614a479a80570902121c773850f0a720f84137827103b63cac1e1937f17050f0e3158c9083b70c24339801f07862dd4404857503b63afc2968e30878744ec339905115ba2ec43a9911b223e3dc41e19094901330ac15d8ef08c573afc211937a8a5b134403b8b3683b72e5c71841a794d62a6c1bf8a7480af3cd4294828b05260a5403d85f123a24f641f1801104e214e428785490a9614b423795cf0cea441c6d386472d76102c02b8357034e13343928d2103b5069e3928f2b1b02317c7ed40579ed20d1c18482a905a60cc458892d9034e015c5c78ebf26fe483421184191f56075488b405789d234b49068e31161a01dc75b80571e4914b62948f3500f617c42a585490a7209c41f1801523a20a4c00f83310f6a1dbc732857f0f2e1cc439b908106ae2384131938d139e2ffc5fc815b18460f9460c86dd0a5a22c45438b01101218aa840c29300f60d1c588506fa602308a7d2cb51071a2b927b4c4cb068e085494d8b109e6b151c2944f07898613143c58bb299fb3da40798f0698ef2114a974b11802a011c63b4b0da8ca2c3459b8b3f01b24d62351c51d10b514a614a852905263b9c0f8452980f62c4479a8293052a3b9c351906f213231742408673139e3c0480e826f04e222644058ba50a5225843558cfd0aa205945d48ebf0af601dc5664d9584421e842634cfd99fa2eba4b0d0f708463c2a44cc961037e469a351cee700f62c4479a828b05260a5400f85f1061241bc84c8c8d090219cc1f0826f04c609c41a883530d46156444c817507fa) (q (ReplayFast.packedGroup 6 0x17f412a4f71927e28b43b54c61804231827b6c2152b3a59d27b4c7370f6a1db27b2ca291f152dbe497840a89cb13941c48b6e9ebb172ca87938c9e730b4c1d3456b899602bc2b5894e99cb1cdc6724f35a8122ffa795d18d012e594a698c63b1825211e2ee8d31108d3c963ae8763249d3c3ead5906a9c4338848ff4efb849201b40164ee7aaa6534c4cd4ec3a8ea32822b5c56b08ed367e6cf82e103093af6085898b21fd3ac60a285369d4f1a645864db5aada3ac2676d19319d9304e2f19456981f304c6da8c0e989f308c19d8b5897df0ccc1a08c4e94ab29545f74ea185ca50024e4c109139138ee974901e8f8f38ec5bd8ea118f9128e2f387c6823f047c2514569842e08547b78a14894702bc2b484a29d4b05245678de49b8f380c6e34e958a7e29ba4bad39912e9379628e81a49b870fac13a4db3a1923bec20d90b89b2f34b483385e320d134b62ef85dd20d533fea9f8c0499db30ac2ec47e98bc61fa2669c1d30b0d321e1118f6f0159315e40288ab252a553c9a64c438436048c4e64b8dacde08e45c64b878bc20f2a16ec2dd202528ce62b8a3288e711cc2b74b37859e3794a764a078b16163c2c88cd294070a4c0b246218c424cda4bbc43d08561312463d14d118d25be4d58dc292cf4f7412d911092570dc45da8a068c5325dc558462199e638a22b2c47d0add12f6805901d05c64192236ce31172e450c1d4879487f702ac856416582ca0fe603d81c18a36015a0b2ce950a363a540e086d50a9a07041fc844b0116023421c808504ca01c44b78e950bde0a5400f85470d86144428f830308da19ac2488165170e03fc80580831ffe42dc4cd83fb08be0aec5d295ea82cb151c00f837524ca420c0ad81c3097a0f0c0b28b750ac912f65ba901c88db0b4c2f782950516007c56293db1b66191c6969087190e18820e0c3f90896022c046843904ca25bc74a85ef052a0a2c00f854d0a8e14440e086bf0ce619a42368b0d16ae2924895446d803e490c9268af7140507062f7828b26ea4d4448887b903822b121fcc96f1d2a17bc14a828b003e11b41fc84bd05a61b542a3854f0a761b0c288851f060601244958275086e18a467690c5195e5aec3238db3257a2cdc3108d2c92571ee42f78267107233fc22891cf092112f600f8e9508da0fe44b782950a8e153c29d851f009212f413a84370c5224ac35f89b0925717bc145937526a21ee44888e490383070457b8ffe897b17bc14a828b049e099c75b8839000211440ed95e726ea4d443dc88431b2e0cac25e92ce87f317bc14a86310a8a1c54752827508a2076c41c821d07f2444c524892b1886210a236c96f1d2a0a5400f84cd12ce153475384f11b02151c2a7851f060633fc23680ff2016020c7cf4cff849e00048f0832519fd3a9e74a854d12ce093c000801f1d6e4dd49a88d811d4e2b1275bc6bf0eba1d8c881491192222d6a4b7c96f1d293a9e26e91589d4b18c42a287150e1a09d422881db10720fe4195911312561a644d94e958a9a0152749c095012e4242688cd1114c539ee54a8d43228529161a28a448b2b085c2ca4e659dd25362718d361152913c612484f09c3f4d5c6e240ad815a43f261ac435186936fe3c38dbe818f031c9b24d3f8d063a5255bc65526d528be39f929a89ff11f4a2c445b815e28ba003c031006a3d2c038913b1eae3d4421f85211eb6145c7a9868b000a00bc8b483e308f63d3c7aa855d09fe228c00180072cee3d6446b85b5110e116a4a9c24d156d14162e7850486970d2c4a94a8b847634fa2a9c6991515092e2a9893a8033092c00c4deb8eca387a52fc24d14bd33ce1268cf28b2b08242ca49d5814e27526dfc7931e1d364620f95829a430ce475240558a9e0152680c72304b626ca1fdc4dd07f533b62f48c798c5217621fdc3fb188d317e46f86b08a53365c2944bf9952a16748a14b97952a532c8a14b57a59e4992370cdbf26d101562a3805487f70fec661446d8c560ae44d94055852a0152041c2b103ae075479c405580aa020c1ea807a80ab11b404183d500aa1244324830b0a260c1429d8b57003e19cc370862913660ae415e80ff16ea3ffa5c3cf512032401c82881d713b91b861ea84910616050c0ab830504820b4c207801f172e20e413a80851f4e39ec05586e126ce2e1c5ba83a9056a31e2370c6e1200d2e5e0a1815707aa118c4e68e191f4e0fec4d081da88db020c23e844b07aa14ec5ab8055003e19cc335867100f60c2c092828b172e03fc7ff900b1e8e11b48084b979d8622c21e1c3c3175d1b86814905320ae1bfc3704b5780aa020c5a5c0d12815279e4d581ee92cf112cafe46438026190a463cd91078f054c0a0802c8787279c2be85791a010e3e1e38f6c85633e5485281d31eb9015604183d500a9056608a896680ab151c145815900f6020c3398055071e3ffc5cb807b071e0f0c803950b052a19c4335801f0562231c5a58439295205047d34b4b871e0f0c00f81db086e099c803950b2952054c0a089cd16ae00b2463d1551c590f0e26693fe871f0f0c6114055810619cc3dc829502b201ec00f9143022a231c1588055026e09042ce900b16961a54248838f08be3ffc5d28f9a969701ec00f84dd089255ec13a9257105245144d9862b25050ac608a828b0562259ea65930b0591231e0ac807b2286045404186730f72) (ReplayFast.packedGroup 6 0x131c10692fb12ca3ad426186130c0e100498085bf25f217242e5821b0b9e09bc9328c1112960b342a5943692cb172c2df93070db1252e4a5914314fa0a1c4b28c1aa6031a0c26184011d6a152ca4652fb8d06130c303840107fa131c75a85c904de16fc10d85cf11624be42e5854b268650dc61b953b0d4e4b2462952f98082152c04752e99b364ba297ac74f23614ba62e7804113564a048e952e3a01a105c8014ea584763a9296fc03707a221c440083e9001a04ba96dc03508424a2a96cc0f3153916ce2ae85b2a59f4bb48d95117a306445a408c0f31021297655a8a5d10562ab258ccbff067e2c62964d001201a10748034c9f81e6327a7cbc215041a07aa7b0cf6103a63e5a679d1ab19e644624c8c5ef00da184c205853127f2092438a89070bb21a644c852ab82e23ac294fc793294647ba5d2cba52c614a6e1239414a4e31a2c9385273aaba49cc319528982e60c9a662c41f1989175e433887110d2459c3ef85d6a50711242745271806a0bb2858c78f041e16aa855c51d215302d404f50a5a16242ac852874f215144f689e93b2a4c7343c0f88b5aa4af096c99b4561807215820c0c10703aa04d601d818102692b5e2f78ad6a2ff17948bf5253990a0e2c5ff51b7a36e025c9e35227887a148a45cd0a321d61bfc87747958f2a22e290acfd3201e1bec8015205894a2a5260dd37d2842403c80691811d2e18ec8c9432384923dbc1918c1b2441294e181852106090c8e1248f6f0646294c0164bf79412489a5b8c789063e28ca1bed215240a1b545fb8b7106fa2d7a5fbc37f07122fda916c9af193148561c695b2a4034d7494451a9833206449574c5fa3520b9462f886ca3ff4b3c701832c928325041f551f58c0e47962f5942ea3a7018c217808ea3170a4c8a1515da2de2c12885c431228d4426375915ca19f03cc8e087d92b8d13de07984f68b2b04dc02e80110b2a078c3854eb7808200ae031802a9b73120c8cf4b6f8bba187495f91b2929f02bc70448199b722dba3bec87b0b12403c43d8945200221ec0b28589219e253c75b877d01a2097c3a28cc9165a20643d8803b006a35e23bec0cb01a221ec4a2816504be103c277840f1d164b6c3be4eb790f605948064af58bca1074987421f843e13ba43dc87b0b120e943b986c7129e0344597452d8a5a0d0419f8af4929f0e942c4894f0ee52c3695891550659253637592b122aa136243dc94d0b13097c3398a0309de0a5443d8b0d05164bd42c48265140652fc12f86732132251403d86690cde0e94085803f21064cec8a48c10961b0a541d2940a8b130a541d2810b02ca19bc3348673128a01ec13a8b0d04be280c84c84ef10f63adc34a81550b112c363d9918b220925164a2851b23b527061be91d28d730a2497a4165874a05943b9894f04e2147c35c496d926603ea35cc3a502ca4bc413392b1138225b435c80d10c621a9c1818af70c62185c12f8449200e4c1488580a49383099c0b283a525e21a64144827125621b54586496d8a9e1ae636386b9129f147c43d46b984be031406585eb0c660e9413986b90a3e59044e081ec8d73083411d850482cb0e94085866f0cd244243b1875d02ca1ae4a249589116e18144a7820f12d91ae635c89aea2134424065815310f544261d281650ce6425c03d95ef074a097c33981652132425c03d84ef0d2a19cc6084a4f949e478a86ac7892d4d3bb610b90d4938308540da89c092633bb40f8425f84be24c443d4c53953a31ecab38c8292634bec629801f09be24c412f85a70f6a4424af283a5289a032c0f6877113aa08544d587330996100495a51e18a623b1a884c93123b5314e2a3825f25f60e9442d84e8984f26841ab4be78ed647743998731135d24c612f893095b7515426f947a921758948da481f83ce1dca12fc25f052a0e949a4425f874a4d2498892fb074a059433986690b4e07bc8a687b504be242c28f80e10afe4f4c40f80630ad613a240fc10b103e1004274490b83de06dc56d425f82a619cc97d851d074a169c0f781b5036e085c8a6915517ce05548f0810b0f6a279c77d85470a3e5acc03093d30e624424485825f23ca30441be8c2718a60ccc01351e5830a32028f0c3a50a3a01ec9a451dd99321daa8e7d259240546c69e292ed2889469e2a484eca32f4f946e1415182a2012245cc8b91d1d464e20e91aca2d307cc9cc9346862b0efc18a516188a64a7a344c7a922c21a2269dc68d020e34ea8b0c20126a9456e11886dd068a1282895c22f00ee1ebc1a2966b2729305660a9664a23f17f446b511b9b1a49c288bc63b04f90fa601c83e925b9444e1498498a21f0cfc4b5510da6be4a4a885c23904622caa881d119186d2fae19c833f17d53c163c58f04a1fb4ec46e146018bd21804a2450e38b2e0c7c34f50db85be52e2299d2df128d05e62998178a1af1d4c8cb407f806601fa621c2151885432e03b8d20a193011cb3b50c587ba012285cd2cf217120c6956883125c543063c493e6a17f147424b4adb82160f1a190c59706422b6a85cce03065d427628e8450a12f17b41f15095891a1daa6f1c5bf0b86378a848cd9b00f5422630591e484af2e1464e82571955421e5c18c9b04ae32a20bcc06b02f142060e98f8c965314e45944fdba0c2106c81d47438f2a1d0c2cb4faba8f60dc27cac24511ad3dc67b8849684ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c5a03dc1cf013e01ec6e2409f8fce37cc19881cf12b21db404f819b041e085c05a81e906620ea41be95811b910df61078217016a07a41d4830b1b9225e4339837c92f30ea45ba476d86621f9c0e783a9041e085c3b68979013e02d452c830303d22da4608867316b637225b4ce1f1b91296628f918892f30eac07f476d866225640e787e71b9e0ea41d5897915ee280c6199437083a0b4434c8de10eda0c2a4bcc3a90756462434c82d1140650da4acc7e7055f0abc00041a783de069a426c5e112f1073e3f38df3109a1f9c000824f04ea373c0e7884d013e02d41d482991c7a4f0468b944310e237246c28ddb0fda025c620484d9b92373c3f39423013e0ea405a82991c7a256424b884c92b337e46e48df30072376c31c91931bc21db449387551bd91db620994411ba9073e04f87e70752256471e876d1bf2373c01c8df31bb637246ff8d17084218e40e7476d92b237e413787e71be60eac1d48e310fce462405a878f0f2e1db452c830b16d2308c71586ff1c9d296601f819b14b237225b4c3a9041e085c0f4830b16b5296652c87511bfd29666e783a91c7a00e452c89270c72376a52ccdcf081e104c04780631ba91f9e5b487e7000209cc68b804f04e2371404f8dcf07563784482841f1b2229645018df896d31f9c1388dc5013e24848548449289e3724000821d041e085c1d581ef1bda075c4ee9297282637041878b688fcf24846e490a9041e085c6d0871703de39543f34da184e224846e7809f00721c5c16986f91bfe506c2f3868724aa46d24cfc3a91caa2d6c72549219b9e42a46aa8287052636ec97e8df8920b4fec6f0484f81a21262426c37b1dda58a2425ce210886365a41dcc8d07aa44fa3a4c9cd09891d1e04a85608cff47b409746378bce24122fcc3b900a2105441d436388420262026c5e30d1a00cc25189b725de1d243a38867009a21a214fc3bd013a4c8206ec4b123c5026601d84a2809b23ec25582271066436c0d5899f0d1a041c123803b077203741b1863b102e01346d085f929d1013602680990f75037636f815d020e091c01d83b9109a213c4258845121e081c46e8e252a4203742fc8637053e19fa1c3c1ab27464a8c1c389211686013410351338c72025c8de92ed18813dce87891350ea244ca7b5cf7303aa074c7b54f739ee643c26d0cda1122a5482869c499092e1374a3d4c1384560ab24bdc7510bc625ea35ac6b50b72304a85dc10724bd128e25180e2993f108c64f4fb78ea63eda7b1c5df1ec5426e2f0868d1ec71d4c7b14f9982f6166c2ac46b58bc61ad492892168cbb178c32e86b49ec71ad492894429ebb3e140198ed89e77170423b4f0987420a625afc2950bd2099c0b2867323a2425c00a851b1caa09c4b178a951e1218ccaae86051e761ed42a596b30e6e23841948af701062d7a79dd09909de3c961c78b649e13146c3d986271a351556611855518b91c461a78e9b0e213bf62ec898b120e1dc277bc63b006235d263cc197088228869a193ed02aa1652012c025144125f64be8c7897ef042c5fb4eb7877e4a6a2cad0ab0b293ad62f0951694d725cc5354b2988562ca273cc2131eb9141e2e58506832f42ac0cb4d4d8f6a24fa4fbc67313ed2dc63cc8b708ad301048e941bd837a3cea104c2090ad104760328d4c815b04740564dbf8f2e36fa0fece8503f90d7e08592bc86bb0d741af411386f6044a739c99b21a530868ea8c209517078c54545538bd6154a588d55f16212e2e0218b8a9b2b0b4c84d4d758bca46b2510c01b1441141e2e185069a374f4c3b94add98ca2b725cad191172907160e287412b9931e6375847493cf0d1c3df4471821608ec4f343fb88ee0fec2384c4f88925122508c62f18f126064c08a111ce639e2508ca11206d30f661e90bb08323bf261ec41708463bda158d1450bb2096c166408381060ac47b181d11f31306e0a286e70ab129f6880835693ef280c640468598fe4264a3a46458c8a1a124a5c041088a023a494c23b13b114366ba87b1194504f611b92b712d903de34184c31d6a03dc75b80f7027a01ec28689f7220d14ce149830a8a1b1a0c261860f0c0e53d21fed0530bc240a209ec0f70d06130c2008eb5027a1544a46413d81ee154475a86830986100426380e504de04f430380f707fa183c6ca9343286e1524a7a85bf27b217242e7820d042a181c2e589290a1a3264288856f0a664264828450d842a3c242b9850d0e2a148a35bc7ab19a104f62df8c3d092503de4a58683098e039410d820d042a035426183fd0802181c3098eb51b2a09bc07b85c90b7e184c2e7926505260a2c14a8a7d27b201049748673005a023c0df87b9027a1adc28d850f1e762a5462e838f1836381253ec6130c0e0a5414985c90b7e173c93285cb0ab2066c0f78a7d01862a546118c5d1f0a22e468d81d116ba306c9644a7d94fa12445624c1b81862a5462740f78b9216fc2e7926518360a4407b948d0b9e265424781ed239103dea4680b500e2173c2df919f132a04ac28d877301862a546118c5d11723bd47cd80f714d1306e60d8c3d808239ba60dc4932132401c667833b187929f68f38f2492971a0c26184011d6a4be44a58a7d091d25964b2830a94fb252c75a86830986100497c89f692cb04ec9a1494b8d06131c106894b260e441a4a5ceb50d06130c20096890d06) (ReplayFast.packedGroup 6 0x152457b8b650a3a285a206c7b50ce61dac399964305220f7c12f8d4f0a3a103400f8d2315ee285c5b24d4fac861ed4339876b1d360a4414387450a920d5c57b900f1e8e1474a9b91811a5a35262af8d45942e46c269bc26500b6023a699cf8b007640ba388cf572496407a000c0010e21349e0008efc9a3f00049224d1780023822191c00106452b5e0008ad69a2b00048d44d0d8002368a4a7c001129d02a600080a89033000440c4c9f80024782300c0010c01324e00090e28f2b00043ca4c87800247f2190c00106411d0e000874298d3000468a4c458002321a5f9c001255d2e2e0008b8a951f000454748e9800223a25bcc0011e41173600085cc96df00046494b6d800239625b4c001249d2d7e000922096b300048b84b4380023dba414c00110512c960008d8c961300048ac476180021d82583c0011d8d2b460008b7894b300046f54a45800231a251fc0011649278600089e093d300044f4411b8002046a029c00100a524be000892e90a30004428469f80021a7a48cc0011231241e00089068cc3000433049038002240a470c00111c122de00088b690cb0004432469b80021a6a421c00110851f6e00087da8f3700043cd477580021dd2385c0010e1516ee00085ba8223000408845978002165a111c00104452876501829893bb30f46cc4313862617624cfc051094d25e6000882900464bfa4b8c22f25892566000871b223524860c18f7c920b03941e348f9868a56d23f3cafb06662c1a356c23d24724bcc35681f08f87303c87947a1800208ec568479d80ee06223accb430eb11e5e1cf940a8f1f279cadd813a8edb00541608f9c8d9b0d4c1c9861a878b12c41e246b589ba1262357c2e70ea21ad2320c1d325bd00a620780288c3b1b3caf7461b82161bac1ba966d2a22096c36686bd1b491456023859c85ab0b541708f78834b02040d243ab87560e241c68bf287572d641c58b6c87530d1405242af850209fc841424b8bfa44f210bc001008a1224957420f89be16aa0f6c081010e282203dd21d0531001e39290e88003000403d851b0a3a07b418583a90a964ff4125800707420e7c1578dff1bda0f0c37f8df283db01ec28e851b0f2e1e843c7820f042e1e741d583a90a9601ec9fe851d0a361e5c3c7820f042e07b43b78ba5133d0eae149829103d628721d4c24b000201ec28d851d0752371400083ab27ae2bda1d4c07b0a3a092c1078217075607ac15789dd1a4e3552157c0011b89092e0008007276e01ea10ec0970c724c82000c0010a3601ea03ecd7329210006137821d00fa01ec6cd8df9000e37cc00085fd1bfe090c6f6850f27fa379c46b8ddb014e186a10ecd551bfe001c6f98001043a1e5c3c78d17049637e414f8de10ed637b43a7807b055e376c23d8cd0855f18e41de80071be6177c00085fd0486235c3a78de70cb64f7c47792e11b810a7e0188c9e8497355468b8031000e37cc03e807b000259dc64f8de0843b01ec1f083f9053e0ea414382ef049642c4169807d09d2126c03d8047008a085c48990b1005e001c28793fd043a10241578d851a4e379c6f68df91bfe365c4b8421d80f6011c10e8d271bce37b47178dda875301ec0238045002a004c1d483ab061243ec14c42af80f601040228007000234346bb8d831af6357c6bf8d65009e1a343a7841b130d0a7e12583ab0d5d087603d80470082011401780070002090c6868d831af6353c6b48d5b1ae2177c10e86410d160a7a125c07b07c201f412584ef1bc1092e03e909884431524277421d820e04246af93df1ae1069e14984ef16be58d42a48cee800f092c03e807b043a083c10b83ab000e069c6aa8de11bf2121c864829309de3614489929704e237240e88dc50a9227720d3c4cd000e09cc125807d00f60ea410782171aaa37e448282931b922d7c0d340078442001c26690b0800f0884139824b00f617b430b807d0002090c1d483ab216209c46e28d551a2e001c02782af07c6474427480151b0a126ca1685151bb638f42048dbb1baa02541dd8c4505a60b5c1648dc08a2b0ef404b87c2855f09cc8588271041e087403d824b1bca35546e283ab08f637b42a48ddb0a3a143c5878d85144e379a110c2730442092c30b807d00f635546f08d17000e13bc276847b093637b46ed8097280a18e4445918d0fda23bc06089171a4e14846ff422184421e842668959098e092c1d48e3d1aaa345c6dd91c10fda23e403d8ded1b26146c6ff424b80f601f43cb87a104421e3c6cd916b294a39b48588a3f098e37e46f68de11bb62a842ae8de70a2a37fc84a874f049501f6157827100f601f44908d170eda3784855820f042e37cc30e8df905221f9c0f6890c91d729145848b388c3b0a5403eca030eda01f46b6861d000235fc4758d7b0bfa17749ad88e711e652bc8d98e4091d7110c03d407d8c3a0004027840f0062280c157827112f203cc03e87df11d637cc00085fd26b637e24bcc76d1bc10abe03d84430c3a01c4157461d8eda187469b8921888a01ea30ec40f00f600041d48921085a10bc6a285fd140635242ee861d16de239c68f88f31c7a52bc699492184421e843b684c91242256641d807a92431db485847e7800217f49ad88e711e652bc6ed476d887a01ea30dcdb909063cea1bed2bf0c3507a60408087005901ee490807a839f17842b0409f8bc2)) (q (ReplayFast.packedGroup 6 0x112c2db8e7108aa3aa4256801f10e6180443392171d5516de40e844b035e07e425885458a7229ba219c8c31b5607e440e88e51aae012c6a085111d3259ec44f88a310ea21b41f79443242e39c47548eab086613fa256c3ef0e8e35041368e0e876f21cc1f787471a2609b46c5420591ca17846ab803908261c4c1e841f99aae230c2db8d86835f16342c58cfb0b1633242c8858b035e117c67041af835e23941e4804b0d4e1dfc3bd858b092e49f432c86732bd607e468283b70ead07e62c58ba8835f230c6a481af11ca0f2424b858d122e06bc2c5845f19f506be461804b0d4e06bc3c1858d03f208143bd858f0b1607c41bd8cc1197212b45958ab1076621843fa897118fe151466592e510a5245e2c6858b0b22336c50388c300961a9c3c181f903e212b41bd8b350a7a338c1a288528b6f37bc2db8ddc921706ec48948e588ba3742461c51f009521e6348810f2895160e3248ad71c91117628d804a88ab104c3898eac889b191c2dd404b8096355c226850f08ba38042c6858b1bd237ec6f7968d0e9e4f3c4508ddd117e24340e48582889b11546e8803508ba38042268dee88ab37446f7845d1c02115401d844d889a37ea22ac81d08ba38046fd8d871a325144a07943d117a018c6db88730e8e375a226c5e7121651421e7d48b08a9012e40e804b1c02113401c85e3236a5a7c436404b9ba2143c461844d1c02012c73e968d114222fca288e808097374422683cf1c02163c2c5847b081221e447289171972012cb4688a1117e5a42025c53f0a7a39ac3a38e0b00963a74544c5ed143f1824319404b8b22163c2fd93b907ea34f4025894a922f14e422e8d4d089a380423d858f197e1d3c6f748e588f6287c23d853911c921e643c88a311825a34a288e9891cb16342c58cc0918738042268591280a5a7c44347478b22163c54445b7812e16442c696790b6d113622e8dfa87db14bc2588407140e047c2d38052879f11741e7843d1cc211243a38eae879f10f46e888e5086638042078039079e21b446088c3081e00e41e7886b11e6219c4398e0111ca11342c8858f07da0fbc2da89171a812396700840f0b22163c4728e5f007210c41e78e7510ce21ac43988f307da16d448b8ea891cb37443a3c431081e380401c845d11ca1d1c73b48e580720f3c433886d10e623049f488c3a8a239c22dbc58d0b1659f2071c5e701c6468c43485b711c91d1e20991528e2746fc9f4445d852a38046b682930516280c14a8e0111861d1c2f883e3005e5a5c6de8dcb1bde377422e87131ca5230e1498a03052a38046b587479bde0a4c14587471b96075cb4b4747918639146b18e1b0bce1d1a461c58d0b161d4c2c188c110da355c4618dd09ad720742f883e3002635ac27796b508dd35b640e82930516121c6ab8dd11b7a372c6f785e71ad302546b2c1d70ac12b4620993e889ff11f427f84b1015602bc56884e6986b11fc61a4d5f917a16026adc039079d0fbe2c8858f00a210541f7494f8156253a147c28f09dd353e50182810531352614981f09a5b1e345af406980d209646224d27a9b640ca300c5e908fa19249ed928309de12d425987b5129e18046b587350f352de68ef85c923be36245bc4c9189720802601c2352ca12fa600f808701021e825dbc01f0972018c3d0420180a6101a0c5c077045e233446788050fe6062c10089709767194c4284b9fa86601447064ad18b4e2b425aec407080a0074252938c8643096c12c898b06412d1697886151a4d28ce137913a853f146c14f440d9bb228ca14fc54b081a0a7a573d005201215748054a7f9eb6074c832493f89be2ecc85648f1a0b2074c7c345af954a2b4c531882b158d10363399638853f19cc1ea851d053e10342a48b050f6a1dac3b98e9b04be1cdc1bd893f06ae374c582946514fe2d746018af917d2308c573858d2b6a0574430820701ae2eda14fc29f0b5e169c26f87b50ed61cdc4bc829f0f6a0f7c00f8a610c121dac3998271249916be3da83df003e2984304923d0b56082c138832c853f1ed41ef801f14c24c5491e829f0856096c30a429f8f6a1dac186877304be1cdc1ef801f14c217dc3999315247a10343a283e1168a14548bd88e100460074a1b853904b6185420384df041e08341428f3d1b7216bc4788d2d173e0a7c8318f5920aa03cc8408a6c853f32447a18fdd053e3ee2648d44511de459c18a934f1f8d2e7e89d8ebb1d663b2c76e81d323623b82478d0671dbe178c47894451fc523c64779167269e3f2a2d7cee320d241ac2d788ef11e2459c3e0934f26b641f25a2c01f050e0a4412d8d4f0c291036339801f081a0f8491e87b50ed61cdc1ef8a61262a1ccc12d8d4904e21ed400f83df07c248f498a876b0e661cdc530840f0a92096c6a483310ee6097c1bd893f0c2a0f942b482870522353c15485150a7232445cf8b4515c92e7ea328b45175e470c5cf4b45a8ca3aec5a2812d1846470c60c4c9199222a1c03b8b009923356c648436183560d826adcd5b168b2d1458a95b70781356e03b812d15a61ebc33e8ac69a9f42e49c6919b220205cc23184069a93420c194802311c110361ef801f0f6a19ccb21876b14c20a1c1488e9b081a09cc30382711a9e356c26f94c31a91356e28e94fe9a932bdc8078f470e8a14748c08d491aab178c8084d4fac861034138829104be) (q (ReplayFast.packedGroup 6 0x3dec8048315120220941488ffe90bf143c28d885e90ef042425d485f90be0994139901110ee11ec804900b201a3eec8028243223d21de42f90110bc63dec01b80b50882099413994830b82170c80493f12016285c8068fbb1ffe1d3c5c782430bfa22ec46b82d31ba64014a878409129e453c23b928112263264aa58e9a90bf2f348074853806e074c25d43b7876e1afc6d344af912612ba3b1c7630b2d207600f85bf0b92495a146c28d093a258c43b47e185262a523e8c039006a3aca3e3c68d05be4bba3d1cecf29423aea3c2c43723c91e0e0418b8e8eff446412d8cf28ef7448c3a891248ecb0964944475795da2f0a05bd475016d1d1e55592f68e271bfc18b46c594e62b545528a63101e2b1a35cc47b099518067c482e520c9175e1c982bd061116ee3d78c0281bb11fc06e45b7872a502a2d6c05d0995065e0cb8a208b1f032c024458d913a2892260c8a5052d12ee13487e327c101a681f9031082a3b82032c06500d10936a7d948c843f440c2ac41198012004c00d802301522fdc252410d825a0e247be40e988061562030c39b22f500262c780e9069a1d941cd875f05ee03a464987690d320b3c10f858f063e1c6470383310a36002400e917b00c21a9c138826f049a043408c8f0d2406314a08cc92f240d04361678119003a09040868d28849b1da4074827105ee09bc3b2839b0ebe324c34c8e0700120b3c08c801d00c2163c7438547048204365a184c1166d03a63b4869905ee0e6c167806101d22d0c0868241049a151ca1b424d8d320bdc1cd82cf01d22d0c3b48061021a090428d8009043e151c3638b2f14b23a2c640410d81d21da428d80090d320bdc1cd821f27920184a8787650ebe0dec1528a3f021a17ac38b858c821b153c84c8c890f8d03a63b4851b00121a6417b839b059e087c08c93c9292a01842c7950f0eca1d7c1bd820d0b5603a408684350dea593c046929721322c1c44787c6821b08343cc963d065903a63b28009041a16ac34c82f707360b3c08c801d0046146c2c7824d021a1e6419680e904ce099426086c508a234a2086c76900c251943b28009041a16ac17b839b043e4f242c7875f0d4e1e8c21a8b2f0db6402c250810c80130a1c3b4869905ee0e6c167821f279201842c787650ebe09342d685911686342c2d884bb086a324c32b83250de6002413a44bb897625e22d8c44b286d16b63b4821f0a96153c27745918b4e09022c6c54f116d14c62988b68843f1b4434c82f70522146c24b824d0ebe1d942c7821f0b1a12641cd84ed0b4e25e22c7c2f707364f2a2c6c51b0522126427186b505ee1d94030854f073609044bc458b9ec2430a2c1d50b06824d9a10fc99b08c23762030c3a500c108165f495c480c325a406886b9292a331c05a8f050d8e097c34c82a9049a1a9c03082cf05962d7c9e48015003a0814112887b043e27543d28583213214ec66784a10dba32ea2c1c25f0b060084610886110b21fd4424858b25ae2a644e08acc8b172f6c4e08bc4827b035c09e458380422a144a18bba843f087c263913f175a44fc630901880c31a6417980610ef9160625b84048747042c4634147852a4c442c44061828e08ec1d192f12c82331c456923310ca347c01e899700c20cb2026d2332c82331c5f44005800a01321c3c005070d0d76002835c89ff001499144fb800a395a081c005020513e6002931e840f001410344ad800a1f4222ec0050fc111560028784889b001446e44358eca1d7c2cb4433874626721fac9531f390fbe11d81eb159e08545f4923487db1ecc5f343cf809e17f42eb431b80be4d0a102c16d0f4106be60496b71de9012e5188c04801317ac42185d8800b0024002843723ea012a002c0051bad00260028dd7103a06bc4728009009637d46f483ed0a3e361a0d7c1af001201c44548274835f23946fa804b0a3e00241028de907da06ba004cd19103a00144728dd70012112c0fc806307de0c6ca07848b1b0e00ec6ee83cf1bf50fb6b4194428637007c18d8435007a0fb21f7c0a718690fb60b491c90a962edc273431b886a018ca4641af809616342c7944310ce459c44e84fb10f204046c78a15061a0c6c0d743cd803e26521dbc3cd0ed20edc0858998879b33c4883826c876f2b5c3ae85ba84db26642f59449089a1762002c0051bd20816288804a83f302840518d16800b11740028dd0835f4ecc6c54005800a219c439889d2cf607e2002c58d0b1e06bc27d84f9000a16c48da41af913e21d40d781f995a21d1c02581f9040a09b428f8d8a840b36b4465943d1c2507e61f788c31a2506be44f88750e8e0fbc0258455035e247c6a38d1d0bd6112438b8a1e835f115444f88750e8e06bc42f826d119506be01d8455113e21d46fa844b0e8e09b40d783d31c2906be02587170012313c2458ad7220d00260fc881d1aae239401c804b0b1a162c2198009035e074c2c088bd11822274436967b242e27941e6840f040a11f427f8e750e2e160a102c1f9103a39dc1f68e9e835f06bc40e81f9118623946ce84b10862451c2db8d8b1a264b6c6d68539142500266ab88e503f2230c40e804b040a00246d684490e2e0fd46d79217076e219a1fac47d0b0500266ab88e50b2216342c7858b03a6160445e88c5118221cc3f6886d296216b41fa800925b910ce0fc88c3103a23946ab8dab0866) (ReplayFast.packedGroup 6 0xf8c00984ef09d20f742a58b8f165e285a1eec6330b92242c4898477042a49ca0d3c43f034d0f6e3238660858f00f452f42bf8a1e146c14b80a1003e426489f83dd07b60afc3cf88dd28aa130c3a49213058e437a15fc2970142426450180330a36111422182bf09fa03cc55944fd9eb23d347ab86fb1e850afe7708edd1daa3b8c76f82bf1d9511ce3a78cbe857f1d3c31d88468143151c465409d8f0e16aa019c0a109fa0a4413780330a3a590202ad0e721de43ac87290ed295a235a019c4fd04c600cc21e809d0522042c19880a1008a146c05a82970a1e14742a785470a9a0f6c239806f135601542c28123052a16ec1ab82bf0a4916ee0858331058a1496856883b0a49161614880a102161b0202ac54d00aa1dca292d01920a218a45208cb5004203642dd8d0689fb146c148851d152a0c2c60840d385924c2c16640a1808a028428e80d3052213f428d852489fb11140fc40a38b2e0da447040a18522011406980a101464fac14a890d003e146c287851d2c760c2c7628903129600cc21e89770a8e251c27e4525808a11cc019843d0a4a4dcc2a3890d12ee20ea292c0330a8e0114239809d087a5214486897709fb20ec828447381423c521c2d37320ae3e1482a9019162e413a04ec51d0522042c022809d070a4fac2878ec4870b027428793ba813b0a440858033087a0a5c053890d13be331c21e82970a1e0f6caab90ad08e500ce14b851d233e143c2e08033013a4eeca518793070a0a4452743858a3a0a44147409d852214740198cc7013a467c2e091df052e146c4a285c70b864f541c284c520a224ec28e9641198e146c14b854b0a921ab411e85ab00de1e343c484fd04c60c2a27ecc2716be414454a832b01fe30f45ff4385ac82331c2e3838509de152c2a486ad00de098c4d0830b15ee36ca04ed19f052e146c28e8033128a13f46cd93d505220274b208cc70b8e13bc2a585490d5a01bc13189a1152a0c2c57b8459a14a30921c2c2912c82331c27785490d5a08f4037878d04c626841858384813b260404e8c850eaa43bc78588c521ed02763a78c848067366c28d88c7121a467c2e3850f008a00cc9f58ec4806713f48cf85db0a1e147428d93d5052e149422c8edd08b23e2422c8289006641648329061208e3f848c2903b077e042434585fb013a0914409452589fa467c2ed850f1b36147428d93d5052e149476d905b083640e2292c2890a4a3b7476f8ee31dae3b2c76a85fb1f2914961488b8f051214947ed81d5202a106c80f45259f1e22a47ed8f8108363e442d98fac89fb467c2ed850f1b36147428d93d5052e0a442929115225e3cb420d87732042149489691310ea6321222ccc7d16f615ec64242978856146c22c851d052e366c8cf85db09fa0a4448b8525a0d640847c6906316fe3b8227ec42b052e366c287845920b90a5e14b82930a3a13f40f885250a574dfc5c745258a4a3cdc0eb8b8e8a4b07545c744fd83e23d5480e8f8903a22e3a25dc51d1a910a5e287845920ba12ec22c842b0a36147446184fd07d616fc89d8f5920ce3e34770906b1f9a1a2c121804f052e412c204891f20a90a5e08483bf012e1f1414b44fd8a36116425d851d1186149448b913b1b2e3d648338f8d1dc241ac0e981091c4e1a2c27e9021114e227c45088010fda1f0444288bf137604bc2c2904b0812415429582871fc9161604b855d1a5e02ec2c285b500ee1aac30c458783a62e3a25dd06308b3245c472851b0a1e147422c84bb0b0e415c7c7906508122524826849b0aba521c44388c10522459481145878a1e116425d851d11ca1a2c2c38f89125e18e4148901d05ce1d4432e45878a1e116425d842b233e176c28e88e50b7a102414885868b7b1164148850f08b212ec215919f0bb6147447285871292126c4788ed71f062dfc80b45879eba3e147139018897710ac8cf85db11ca146c82f9059209e1d3c2048949208a126c1448fdf2d3a30e222cc51d11ca146c22c84bb20a23d4489d90570bc61d3c7c28a1b27e2406414391b11fb912ee22c842b0a3a44ec461851b0812252424d858712c616f47c7810903a612ec82645bd8bc623c43a7868b0bc60efc76b8f83209230a49f8810903a6401480b88bb05a645f42de85250a7e14f427e83572296229c1868fc30f9e4eca2dec5e307d63f0c12185fd0ffa16f414391848ffb074c3a788df0ffa230446d812f19a61be47cc49638cb22a5c7a78f5b11e31d3c31c9173290d161e89d8f55077e19646cb90611f123b74832904702121a2c31c8097280a221c45184fd0a4a0fac7e482432641116628790590a1e239422c904f0812411222cc8e50a1e413c215851b0a1e14747a980970c72417c478874f1292126c22c88871182161c2cd84ee929310ac59484e6925f4144204904691cb10ac4729098923f108c96c4917885615a429f85bfa7b216fc9f248e58856232e4658c8091bb4e6471e8f6d0add232e29c854b0a9232ec596882b199d231e1488772918b108c64048c3885617b430390970c66004429e93b0917b380c19448a99efa1d447db488da1da1d3c87448798bda566c947863290bf2cec675882b19b11fae70e86608cff1fac3ff81d30cfd03f606b80fd111a4b9a412c38d129111065c491b2862b217c7a3850f179a403c24482891fa609cc806844104ca3eec2fe93a12022)))) (q (q (ReplayFast.packedGroup 6 0x7323fec0330a3a0a4c0f88b8f057e0e3a3f3c4cd227e20ec24747d182ee1bd46da47cf85ca3e323e3d12116020d045a747c3a4821bbc6a147b785322874a24474d97de2952385c58507651ae65d7834515c91946143874c88b315bc2b68213268900a60ab814d165e15340a68157165e08840a68157165e15240a68157165e11643758153066200fc0238011213200a413a86270c5a147c38d865105263af45b6402984ce096c28f853d221200a471f46518a92011c02184992132054c01f80170022099c88c93b10a3e0fb47328e3e88b32fac3f34373802e004c00883c686370b647a2428185020dca15ed383205102be05782030a3a00aa101c7d11da600c47a540af84e602bc35c802b040638440cd844b2d123434b1f826f287a0c6c26c853d0a3e14740318549099a01c415e865108b200e47a482e31eb519468528d6f192e32944c28b2288b340cc1719012857b4ca422c4203803e02bc13786b90056112cb44943d00c609cc77385ad0dd2147463a82030e160af4328846110a2599c2a48155128d0af605782730d7200ac2259689003e3b9c28e8c7500c650f4374826f033652fc2e985d91a460af43c5d2eb05ea1e2a15ec2bd0f17144c860470b803e11ac22f85d309de1edc691420392b640b2057c26f0d7200ac05785490405063e0c7831a8407280c27740af88fa137405785ad2d1102be00f87990f161a04341820304e61c82016c9cd005a02bc26346b98a9a00ac28f968900c6017426485c184de09cc4df455f81ce12fc273c0f70815130e2af8f46805f3d5401b8f88805700ac74b83872276146c51985510a9217044df802f0986154428d89bf092a1ae4a6144c39d2e0e1c89d84450986139c35cc5ad129500be2a48e97070e44ec222802f09de130e74b8387057e3a42017c5490aa23a5c1c3913b088a146c51985c1137e11ec7488c8d0ad21324073894a80573a5c1c3913b088a146c519802f179a423c7488549005609cc4df84c319191706139913a8a0f007c27686b909dd10be21793e4895708d41d688610fea46744698bb8870f3d2c01b8f7e86c717ec04f4227a73a02be0578222839b0e3c5c741a98dd626a20b0cc81196213445594127809e00d42f083b90486025c1f48b312886129c11380eb10ce459c3dd93b302c2049c0d484fe800b0b7c002417d8d1a00e41dc82df11fe041c1b189b711f61f1c2558867039a1e9c0be8833070e436a23bc4cd1a4a0154626418b89aa062c9c3436b8d8e0fb2147d6891025037e0b8802d139a0ffc06f84ca842f513c934405584de0a3c222851b0a3a099402a85510a92252c02f830b152a3ffc26c8a311615015628e851b088a0a3c13987cf008201542a5894b286e52fc02f805d06162a546118fff15ee352c57e8a650e461d9426882cf1172169c3858d2d06d6085c14c40558a1e147428d8445051e01542b4855924060c2c54a8af714620c54851405580aa0a3c22284ec80ab0a3c2228e9504ca1f3c28d82730a1e147423b883b0066120c874805520e111de276883b1efa43bc7b3838f21da428c87390e90e9e178c1728a22851f1114147444789861d2408a90de851f147423b828f0f9e227c9ec85f30ee6111c3fe8f7d03e2152c2a881a301860c5454a8ea10f8511de44f8032851f227c9ec85c10a0e1ff44548c79291a4fb4a5f85ad051e11da454c7cf113e4f642e085070082023ca5f85ad08ee143c9cc92ea888f227c22393d90be643dc3e790f50ee643c43a7851d00663df40f88f6b1725227e02087fd0912141c23d85ad011e11c426f87cf203a0104085851b0a1e1dcc7628ba48a0f1f3c085889f133656543fe84b32906141c26f8b330a3a07c4453cba52039227e3fe83df0bda17cc038851d04de13bc4df8a950616152c29c879a90ef03dc9f24847857e40623fec7fd0a36147480c826f10272a541858c5c8ffb152c29c85490a36147403887fc8f9f2f345018d9b211e204c557826f25f2146c28e850f06162a5462e87ce9027280c8478d9b179a01c428d851d0a1e1f3c64685490a9614e43fec26f152a0c2c3cd47cf9efa43a47b390e5071e439c01b88768f8b3a542b44055848601523cfce0316211a5e90984c50d2e1a64621479b98462c047d48c188f0b118490947639efa3ffc16b8fea8b5b018c2d6475d89da13bc23184ca8d73273435c4757837e5ac210ec0310bba087237dc6070f090f7630383dc8cbb47aca21464783621322322c60d0c8918a63ae87628c3307c475f8b8e8bb705b4a5e45c782164cf43d045bfabe6135468845bd8f121e443cc936911c116eea9f8307184516be243801489ef00c42ee842309ed13f623d8014887f46ec5a443dd886e53ba128c2512011081e0f081e5044506ae01d94d0834f5614a3a8c1e831b48243cd415b959e48c200ac0150a923a0a00ac43f09de005427e8271087e17b467783e300264744142851b0319005629c8271087e17b4319860909d213f40d3916b05323c241f180130a9647441ee8605289e33bc266861707260dec1f18017002a47440ad86a705ee493410381ab29e22cb2103d4650eae02945e9415b860e54ec15489a702b606ac5f28b55221a2f1a0d5d4650b5e035c2c2965910c21fd410385bb0356318a2ddcb8312e22b922c2c7af0f563422292cb4f194e01dc56944fd84e210fc2f6916b23a2) (q (ReplayFast.packedGroup 6 0x13bc2d291e515ae180c2e78cef0a9651948fa86050ad6133428f91b906060edc2f585110d4e185c265856f01aa086c3a188b1053202d461b8a1515692b5e55e91e50b9e1c5c67785cb0c1218148fa851b0bd61a9c30b8ad70a3e144436a827304e22c4458b84ef0a964b4ca32855306522bdc7678b2d190201dc55a4b17a42642b495c83fa962309cc3a2928302c241547ae9029039a17948da828910d623cc80c94451c6a3cd2578c6b906fe31cc1a28b14957b1c5c3538617157a151c6678705122a218cb2691d515612af638b854f04412ad60528ab490a7099c803902910a64152459d0551db23e142f290770306129a429c5e51db240dc7e288b31fe51cf608488528d530e6c9694679900a22ac48781d9915e4a5402881d888ab2184b2c43f787ee117c39e41d98f561c1c9a6915b0dba177c74685fb0d52238c3e08873102e076447e867908a92abe7d784231f69241607389051f2d29de1d694cd10c2224c53b92ad157a01dc59a4a7795e229dc8958be0857f0f5415f4697808217bc290801f155e03dc13686970a7e102a585c50f209d204620f881094631c743dc4395872a28c257dc1bf17492bb62ac829729a9274e0288eb6885b17b4216964a92ff0cc43d18d2705ca3e0420a8f7e80af25fc36380570d8e007c4d683a521fd26b63998731245905ae0a4823b02d6274c04389ac92ff1b1c8ed48958662008454246bdab3e39321bad44f14be484a136c0411e4d059e4cd81b1215901fe501851b04e62bec4bf826d0c4e2bb41db81670a3e0a543cb807f0c12181c2e482710bd60a4c024837521061af21bac49108ce1af41ba8e65104640747be8b831ffe3b440e9818316391af6732889480ff146c14a827315f625fc136814f02ce152c0bd86090c0e180c1698271052627e42648c8d071e3e1476c8e652c1601fa0b3cafb12fe09b430486070c0617241db82710bd6121c245847d04e60a2c35e81670a96053c4fc81b08d7b49345ab82f90091059e1db8aed15f625fc136848b0c4e1e5c14985eb099a181c30286030b9609c444a851f0a22360435e893f0a72059c07f8082912b30cc2ba8ffe8d7b156444a81b084db512435e826c95f7280c5768717042d2bb633983b695cb07cc8bd91191f412b46264847f099513fe0ae84fe91531ebc1a08bbe901b203442b88a925a12b360a39084915f08c445782ac958f0e4c5d04aab871a2e1254dc2651e192a662a58b2c952f5a240cd8136850b17441618284951f04242ae82691abd1cae53184d516911136395929d24821b6c15495db089927eea1b93431a1a27ea006d26110e21fb40e88c41001a497a113c22709252a06244803294fb0b4c73d478383e21e0a52fc607289129560858a8e949f1814a244a4d868a329a519cbcf165a20ac5e9480984e22022518d225032e22b2511d4e3200d232e6e988cb05ad288662b885c916b4a4c45a928492c71c5c4b14a1f9332198250dc2f71bed0fbe0a483ee942b1614601499787260ad44f395bb0eca010c5048d5d132d281e7898356934328e4a2a426b84d61c7c53e488d8716268240fc88d21dd079e21884b909d1065e0cb81e303ce4bcc08581df018a1dd45c586c101a205540a4881f09de13ac2a68a06903f078c0f392f30216077c06287751716207c138909c903f034440f8149143615620cbc1e303ce4bcc08581df018a1dd406885490a8e28542748289032d207e28980c503ce042c0a4853d02aa2e2c9018356832f424413881e30b561e1c0ef81e706ee147c40f80c5143600cc0cb801f02aa2e2c50a8f0d1812058480c4a1b83c61c742d590990e3e00cc0cb851f03ce007c0629091103e2e2c8288f0d203229046544a15829205541e38b8b140f039c61349df850e0c2a4eac739118927062fd85fd20f126ae1a99373000254fa4d3c6991a3d1f0e3e1832c93430e045fd49958962125a4c2c41d251525f607987dc92ef1d3ca924247877a091c083821c851b428c77990a120fe429c146909e92e70bf44b1ca59042d231ea498faa8e7f1bfc82b45c38b86231a102c73f149906961a8820482d705ac0d249178f22245a09cca9b027100960098024870f3a5c1c342818e7e0a024adc23d267d160630585809293002473f476d80461db247cc23111f120761a6881c86e32c242ec42b1a6d206e4350837084930924158432386463a3a49dc37b24c524461bd891086bf0e4c1af468989aa1a22495c5e1232515ae10a856a923f25cc6e349178f12327a486c7b323b923ee0858cec8dc3042c37048f1821624aa472c2d3172d23760218d1491b71fac719866091af034c2de8f1091970b641728f7884a309447f442d79f1e3ff416b8dd2918f174434c8e28918b27e42ac41bf803e1334646845f037e0f7c338848e837f117c0df8acb1de20f8406784909187131c3c9928c9183166c84c48bf8416086c5af431b9e8e0c6c7ad48bb873e2d2a454c0b522c24a1244fc4df211520ee0a387728d5b146c1854221965a0d1466740b98a9a02e428e851b044215449ec80410b8652fca1b897d2a7508863fe851b0a3a08845238c108173146c2a480330a3a15443fe8cc901721ab23fec4cd057d1ab654a830b0c322bec5ff8077150107063bf93f6802f17c43fe843d09de152c2a483e3002e004428d851d006607042998b2f05261ab43c141cd83e2) (ReplayFast.packedGroup 6 0x3d6c7a985df05ca1b8c34584c087cf143c28e80170902121c1fc83e704e6410c8028f83206a411482690490d160b9437f84170ecd0f9e00b8481090e023e03184450082023c3e2853f09cd0ea600b851d07f21e8c1d484811dae3aec76e8a270a1e3b6a1dbc5fb093a13cc2c943a9802e12347594319a0a6415c827900718523e12173c46109950b460cb956284d73aec10bc2e71dc506ae00f92b4831b007c4b741699d0a4dd40d54083940649ea03dc823203100660b485eb00f6007c37d80190892020c361816482d3147c00c854f00f60064224851b00fe213c13885eb00f6007c37d80190892020c0b286992952113c288851b0e2e2df4621872328e62bdc2a386bf174a402a0b2c7851421020e00c844f0892103c28d807f003e01ec38b86a70c2e020c16880d10a3e059450892690c6a151c3a2818d1eba05a482a416580f60b440688083042e033c06480190892007c38b86990d2609ac3918af70a3e401c2a3816485a30064224851b00fe126403d42178a9e00620c6c5832a164d9c85b87050f5e5172041c0190a9e063400c87170d4e185c2a3808326cd063613382710032113c224840f0a361bec03f818d200e0be44599028831b00642278449081e146c37d807f10a505a6493902882cb4d9ca8590b7087e04b41a18f7a810724cc1d4843e803300648f28609003e1c5c677851100fe01ec2f580830632085c28f816502d20d1c458924d0426086c4a4964116ee0b4497b90190b4a22dc0c6856f08fe2852168c4df112d059600c87170632147c2f5944f0a96085c04191e50c12007c28d86fb00fe01ec0b284df127e225c24c878701ce5234653827124560a24181884f16fa2e9c1af857105a1059600c87170a72152c041861725ee0594a328ca714f62d3c5eb807712e21fc4402887f084e33dc94a83e711d50c6604180190e2e097c5d786d501061c5c00c807f14b24b4c8f286090a3e308c18c82710aa63dec3b181d520150c6600c91e50e2e152c3048cef003e17ac1988af70aa649320d5d24d15ed020e00c85390106059600c807b0e2e147c12f8a0f042d020e00c8165010605a68f286090e2e513c677801f0bd605a4926938d12e60d1c109922f24d105a600c8717289e01fc2f58949056a4b4c9344165a3ca1c5c353861702ca2074a3287af014a05a41a286dd167d05a6380891510c60ed457883b282cb0064041c54b0105048e11a822b14e5020e38b86170d4e519407f80a48033146c38b8019093609cc27686fb0c2e1a9c03f807b091e47946778499014e11e40d58e65093632346538ca118622a9436f923e80331c5c0b28ca70e2e17ac8f286050a221bec28f801f19de09c413983b72aba01fc03d851b063212643ae80490a0a05a430487f9246a048c4a48c3f135205941fd8571184600645d58c4b010515c636a82bb16ed006638b85eb23ca181428886fb0a3e007c677827104e60edcaae807f00f6146c18c84990eba012428281690c121fe491a812312920aa494b8225187e4aac4d484cd02ca513c93493cb0e6e165c3d285a3119a211400c808316d5006638b82730df617ac00f851119de147c13883b72aba01fc03d851b063212643ae8019092d0fee38b85eb23ca144437d851f003e33bc1388273076e557403f807b0a360c6424c875d009214140b486090ff248d40918949092e00646a943198bd61c5c00f86fb0a2233bc8f286050a3e09c413983b702ca557403d8ad109da0c621dbc21b13f23ac42ac431999ce2754568416582ca02d4139807f003e01ec28d8497093213b437d84b50bd61c5caae875d23ca147c3538617009214140b49297044a0edc0524165863205921dbc07b0bd61c5caae86fb15a2118c00c4319a3ca181428886fb0e2e147c00f85eb2aba513c2668c8d215a1ce4106821b143105960b285110df61c5c28f801f0bd65574677851b00fe01ec24784ed0996083410d8eb1252e0c620b2d1e50c0a144437d87170a3e007c03d85eb02ca118c1db847f096a0fec00cc33123ca181428886fb0e2e147c304851b00fe007c2f58273009226a428281690ff248d403781231292285414c80190e990fee2f58717003e1bec28891e50c0a147c1fd83b784e20eda1fdc07b08fe09c47a343b7aaba513c856873904e623120b2d1e50df6147c304851b00fe13b4138827302ca401a0d5c81d2a9502760d58f7e80f72af403d8963073e2af438b91e50c1201ec4b182fd013a17ac27782730c0a25242a583290d4e185c5c78b2d2cde30dc6408ab500ee3b3a04ecabd00f6258c17e8273076e4794180860923ea146c04e9099073e0a445c7858b02cb40a473288b2813b2af403d896305fa1c5c2f591e50c0a18244a483290d4e185c2a58539073e0deca328b2d186e2ad4640936f00ee25aa03dc07b157a479438b809d07f605948dc43fb8bd647942e791f50e2e33bc2e5851f2c8214447588609133a156411e8271148622b468f8302813b147c663407b957a2b5c8fa851b04e601ec941816120323994906407b8e2e2af4138827323ca147c2f585110c06173c67785cb0c0a47d403d8739242642b41fd8215041a27e42b8809d0ab101ee55e871723ca2b5c28f91b904e20c0c1db85eb19de133427785a50a9614e445b8743156e285403d80b5190258a435b8a33254a297250acab705311d0e38b8abd04e2))) (q (ReplayFast.packedGroup 6 0x300463889e309321994a5183f9191e1e447ce87a9185a057419a8c8d04650696948890b0f0e144ca51417f88be4eec46184910a2e3e5a07ad5fb2b4a03b41988ca70682317407a82b50eca199a07ac0ed2b4a329c1a08c5d213257ec2868331194208e407a8a9302fe2aa41c083b310c2234411682d714d903d61a08c5d18b203d449e965919520dfc2198b8281eb0d0462e816d10c223440bf8ca90702053c1168b8313e2069403880d51f2e02d407a417f9cb64262076c54b2b462a9c3108cab0a965424076837b15560e0411e931318b503b62a58b212a12188465587ab0462352c26695fb06620ecc42c92f7276a327439480ed2522482c3c4956118b606cc27c80d715c103b664e8cab0f5608c41d98859170a095c0d6857b01da08a40bf84ac8ccf007c3c746218c42152c26695091a96007cafd829f260e082c34b86670cda22c234bcd4b003e57ec247846111621b4cb1c4621899a4bdc9cb95a282b705240ad45f198fe494ca3a458b8bf617f483a44c58b96096ca6544bb87f22074310428d95220ce4533407f80fe0a345018f1a87c71cac58f428d853e005a047ca8d09aa312203fc07f07c2005a03fc521052617c41458a0307c613143a3808f0a92152c33584bb1b3611bc00f83f90a16162c146807f289e2a245ab88e51c86596a2c5c01f01fe0d04294965a851b133414689dd0ae9142e1fc908b14be09d2262c4cd011e280c2f885490a9611bc00f83f91e0e09b41ba844784ea070629c83ea811f280c646846f099a07040388697011d07062f8846f140612ec35184c507c2323400f84cd07f20a4c0e0858b24261d2435d850b088e204a2c5c5f108de280c25d86a307c213140e0829319be280c1fc827500fe147440941c18526133464686a3003e0fe41ba82750f72162c1f589410382323400f899b27ee0ae434c8bf918b9162ea54858b1dc91316646801f099a0fe499684c7098a266c29f83eb0aa2513c13a44bb9406366c25d46a3940642622d7c51d03eb07d42aac673002d122e8d58e290ab107d60fa8487002d07d65018d9b07f2146c183848b052607c40fa8c5d1e4907d62908a031b360a4c0f883f90a360c1c2458f251b36596c54381f10cb2005c6128b6502464ed43d5838d1d7e307407981f48a4301c4382448b89160fe416ac2d505261d8a245c52103fd0b6e3b182d585aa3dec16d8fe883ff0fe48c540c19406122c0ff80c11ff20fe41458293052a09cc1338fd11fd60c148a18f451d9a02540d787431406122c7fe801f01823fe42f483f91fd219ac351924d1fde297c37c85af1fe603cc2aa8a568b5f03047fc85af1fda3fdc2f38d648d47105420c8fed090e3fca245c0c100323fe20ffc0c11ff207fc2d78fed0ce6280c27780c11ff209cc7668a0313ee10547f783b78a92297a0ffc6731fe603047fc801704e63fb4766841f13ed0306060867301820fe40ff83b71fda12347a282931fee3ff47f583052286075c3a986a316cd0ede7fb83b71fe607fc7fe85df01820f2420e829507963d1443880390e7107fe38b875b09163de405a83b703fe03023adc3b71fe603042408fed1fee00e442688710e731fb4145922b1fa252d47f5448b876e3fcc28d8fed109a21c43f68ff703a625741458fd0876f03042438fed09163d1423e8ff1012e17847fb82931aca3faa060c3f9002e3fb439c828b003e3f4450184e9052a126c7a28039012a0edc6d3910705263fac3a183050bde2b1465788fb0c6a3fc4a1c80c08e872b74b5b8724876f1ce450182951e8a13bc00b8fed0c2e0fe47f4874504be27dc5c78421076e1d6c76680631ffa503c3a1473994061ce23adc7691fee075c7f547438dfe317c7bc47398e2e005c7f68ff3083a213443887ed13ee005c7f68c8505260a2c7f58fd1071a257238bc2951e89094e7cd8a691dea094c5a947058a36023a380d23b1f091b7e1e4888f20ae414c80390370dfe0d8a31fc0390c7d0cbea3a8c3a840f088c1038db1065d1b7651a82228d63172c304946c8d272c2435d87b88c6f181cb408a128bd70d3c3ad45cf863a45d22d1c39b19c9164e16d86368b170fe46804583830a2c147ff4571a23244242ac4553804e3012299c021199104c60988e628a2b0fe4299450993ea02ca282c6e3114a2a7a279d4cd15fd139e596812d171d130698a84ca893b052443d445794821dea213c5ed0c65105e26b8a5087f714748144285850a4a1c16740c181820724b1443ef86822ce21f3d0692066104c82043b79ff2104c7f743a98a12328a16bc0d107dd09ee4aa900e84d30bd428a408f87520f9c00b851d088a143c243848104e60fec24683f9011e419482b8f8f20be29fc01b8a270aba042454782d305ae09a42cd88990fee04bc0bd826d1541023e243848104e6143c28e83b71f123e147c38f8b0aba105c4438883114621d454f800b011e3e0424e827a882f14747c4850f1f0e15749f1828b1eed0ede04b8487090209cc28783f9082e4184805905120b21bfc2ef82e50dc624048c683b7011e40ea20bc037012e143c240848707f2074c20b900720122b9c5478109234209a445087e3110a02ec2698456882f025c139850f05ca289c82d86ff082e221c44188df0f8250fc4f586b0882f143c243848104e6416c82783b7011e40e21dbc417076d0fee24683f91eae3d1c79b8ad91eaa) (q (ReplayFast.packedGroup 6 0x37c2308eb087671a043419138873b446426c855887174354196422d861e016412a41d9a6361df206cc5dd204101ce0ec838b00e632041d2859904de1df2039cc8100e632843d88aa5045a326c5c1962d0716076472d867301b2301c05a83892cb249bc43084cd10ae126424a849d00a90e2e116838b210e02d41d98c80871732a41c58c8100e632841168c9b0aee0dec93784cd04721f3432c839f073203446038c590a8212521c5c073194208b464d8577154a119c1c5839d180e47640aa8a0f2965119e0398ca1045a326c2bb81d904721f34937805519021964266884e873b0cc400f83810716316460381b90f2e58244cb950683b3320423381d908ce2a940398ca10f6208b464d839d170658b472d8673180e0e24b2c926f10c2133467e8857092a12761cd8453254231621cec46700e632841ce837b03e2127401084cd091b051c4a2884e873b119c988801f00e6119c02b8ec3191a24142668aa519421ec4b2c88591092329c58f8c15192a32dc2c4822d1936007c24c849507be147428d850f08c207c453085d9073a4304ab98c5888cf01cc650822d193632a42bb848d0766119c91b448d845a02d4068908688cf0dec1c5940b180d0ece0398ca1045a326c654857704722e0c2ba88b50f9a49bc2298659124503660398ca10f6208b406c41d980e632843d8822d016a034406ccb832c5a03648578ca718b21b1c33985a281b301cc1168c9b170658b40d688a91cb6301a039caa50a92329c1d98b8303b2152cad28c1310ba243c455880510b22c7c115822d193606b4ac58539192a057c8ad872f115e4a542678707095a01cc06c898683b30ecc0ec854b163d0ece2a48ca70a962c7cad2825f19522804502846704621234156422d990208b425483b3195112a6254822d0ce60aca254c22d0a7232541bd84a919520a7c2a58549163e057c65395a52b16456c47c807d0d4e2174092950d0a4512a611683b38a960ecc0ec8b1e87672a941168539192a097c2a5854919520ecc1bd8ca70f4e2c7c1178a01140a5694b2c848d90ba218c33c43b381a24c22116caa5194208b43d883b306f61234654857507020e2c4e28c59180e1d042db9561179602d4a838942891b0ecc1bd8aa5194208b439a88ed194e274458f89c517060e246038e5b19010ece5528ca128ea08b60df94b283b308c43d587450aea0ecc43088d1170607641168ca083b31d1411887ab0aea0ecc42e890f115620144318a01140a14e464a8549194e29340ec44678a72325222dc88f08670f5c00b43d98aea3b0a1ebc981090e1c22189c3f904e904c605e8f36825f153466f410b87aa00ca05dc51b0ee500562938fd70c7640c2007c7d52765002e0058f490066407428e8f7d0a36408c24690210e9e178c24190170c72196c28788ef0b1a406a005c0551da202d4189800f20421474005400f801e40641898015203e02d402a8ed10cb213dc7de80bb202e042c14c40bb802a407c007901900aa3b4427b8fbd084602d47918e51202a10ac845849b09b5003e28e8313090e408423d90170c72025c1de901d087a01547688031016a3df40f8937f0a1e04c480d87e30fee042469780bb025e222c03b8073131a003a189c51d016a07c429540158626005442343138a3a02d402a8ed100160064811851d016a01547689021062613f4791901d03e24dfc3b9874f14e90c4e00c90232042178c28e8f7d0bda110c02a8ed10062405c28783bd012e18e480d83130c662a2421685f71f7a582c12194608627006481186f90e3e0c5c7ff41318c724634697850f2035002e9bf83f90262002c8094131890e01fc80c400b9efa3ffc0c1800b0032408c54a813080173ffc0c18071203e2d042f087270016129a085cf49021611ec058865520323c8c2118433202a184c036826327ee2a941eb83d9062510ce2ee80310fb910962da8d74866b025c08493191a5d0b5e22d87da84af481416d42298a7e0faa0e1c457103d06ce2419028834b03f457787d282ff496c288904e81d323bc44e8a25161503362f3841523f23972041c29314a9012e48d95df0366020ca5187870f220694aab804b003e03348aa81f10a6e147428f855909320fe44d78720819b06cc0d2891b2bbe03342338083037e012ca5187870f2205fc94f93992aae444c1bd801f07be0f8428d851d25562b3c2ac8797003e17644d785eb0386348a025c1bb1236577c066846703661994041817f21161e5caab81a527324a7ca518787037e03a41f087c507be18dc28e81f104ea0cc41bd8d392a26176428d83c912660f943c881c30bd6012c3858a77084a21720e1c33106ae0b2c4d58cff112a13cc03b84aa81d3544c24c83f90ce226cc31b82290a3e0f1c69180e88367143c24c8a032aae140400f850f09320fe40668567034a05fcaef9515143e06cc44783eb14de09d20d9c1a502fe144c64681f106f63b0a066d3bb0a1e1242025c1b3034a05fcaef81bb0ab254544f78abb24ee03342b78791044a082c229853707ca1e5c6048d4b0096070c6518ca5154656d44da80d910c21e0425741c38a1a070c5538a5b191a53120e1d2b3112212a2066c50103862aec3c881bb003e03344c780530a6d08ce64683fa8453352424c41b382fe069464581b303e20dec6469474836705fc0d28c8b2bbe2c6c0dd812502aa05040a9851d0a26) (ReplayFast.packedGroup 6 0xfe413a85e90c6d145e50184ed000e07d40e68e6500e5145650184ed000e422c0fa807304ce223a1afc591044507d61e4807f03ea121c1fd41af93ee06ba15ec3f9039a512413a4253a4a63ffa0eec25b0b19073614981cd03ba0af4b4441dd87f2001c0e6829506be020c42d8a9503ba2d6c9bf8b6483bb07341fc8a95000e216c409828b06be020c03887fb04a507361af81dd039a50dc041826500e2001c2f7870d0e2a241c14985152686216c2888517094a4e642b38c5d04a5159e1fc855f974a1f6a129c253016f02dc80e451787f21c1c16d8c5d26524ffa28ac08303ba1c3414a829306be0734a5f94370a420fe402e80631e2256a435d85ef000e059c28f8c8d09da34ac49d901886bf077436781cd297e0fe415e82930e850af60ee85c10df209941398521000e0174031864703623234814888f1f8a27fc82941dd839a52fc00383f90ab20a4c15e81dd06161d0c28994fb0dda1bc42c641dd857a148413981cd052609941fc8559223252fca1b851f0d860a2c18181dd000e0a542c68d3f09da34aa15ec2930106001c1af82bd10b607ba1afc521039a1564a5f80072d12144c54b805d00c61654a7d87910f322aec0d886471a550af60e6829304ca0fe42ac9119152a204c3bf41cd8aa20732147c4b90abd07360438193033602040e6877b0526331a0e6c2930a4209cc04181cd03de0b4c288819b02f60a3c64684ed1d2a40a41fe888f209e3e140848700851f020c0e681ef0a220a2c0438081000e087c5d2901d16ea06f43ad865b147d087e22f86e683df0a2c003935112220a4c3498acb114d073604083f905260a3c041819b0fc2001c04381930b8e0c2c0d340838ce6001e1fc8007039a09cc501909909de020c14986690cde1d5c39481ef018620f20f7c1cd04e6001c33483f91406426427780830cde1ca4132857115d5020e290827301050736501829503de0a4c2779099039907be27790991ea2001c1fc81ef052607645c7821f2186075c851421f800e0a4c00c8029043e513c39890fe843f001c4fb83f905260764334828b04ce005c27790990b1215d4303821f174e2074b148b910e6e0d7a0f7c29307f209d400b84ef000e0fe414581d913ee223cb02861327ee58a4a068588800f280c351829505160a4c277801707b6001c370851503de05547a89019171e38fc0eb8f1e83df001c35182950526280c27786e10a2a0a2c1ed8017057a40a41fc881f2d11001e351829307f2280c27791071b4e001c2b3869503de303c82841ef8d460a4c50184ef052a0a2c1ed8017205207bc2f883fd1ea23bacb0280951aca41420f7c293052a001c324915103de08ec10586a307f2280c27791071b4e159c34a828b07b6005c132839d27fe2bdc582853d27ca223a003c517052a0a4c50184ef0d460fe43708695000d145e50184ef05260a2c14a86a307f21b8434a85168dc3147c0e6451787b6280c00b910707f21b8439043db9b4e441c72487b70a2e0f6a390c819111e1cfc611853d137e5912370c3f926d21b843c887870bd21c8441ec73f1845001e6078006903f018c36f40838106223c4fb48199812406240bd367068a10fa3ffc4d514e51fe681982e51efd1fae20e90008eff2bdc9ff44bb87f212ec3bf85588fc7147473247dd8036008c124411794ae0cfc08b475787f20a4c34a46e38016404a2aec01904e9156e8bb87568a0b35f451784da83671cfc5238f8520a2415c82790530bbe1b8c1df868b0212240448485050ffe21bc2ad855d1376410c7a882651f8a090c2fe88170c6a27940d991de8e7f414c39f900685cf136c29382e688bb035c22e47db9f12402c170901c87074d24969825f171e2ffc1c18f7d025a2a623c0c23514e11bde7828780813b1bdc04e4467a30a249a00fc01f08cd0ece00f83b283b3007c0ec44bb803e12ea245c01f0915105e00f8416850b007c1424169803e05a2294c01f0a51059600f816483d3007c0f44375803e0dd20b3c01f02cd1f5600f89ac8b87007c2e14371803e0dc23e6c01f11b51f1600f87f88f53007c4cb479f803e1e7a1b5c01f06d5037e00f80de805b007c01647a1803e3b9a3cbc01f13251e3e00f87ea8f0b007c45e46c1803e1b023c0c01f1689103600f840c8efb007c98d4321803e0c821f6c01f07d90abe00f82ae8ef7007c3d04775803e3c0a0f6c01f03d91da600f8a108ecf007c7114763803e306a3adc01f14111d2600f89288e87007c4b24741803e4aaa09dc01f02751ce600f91008e6b007c40c472f803e47fa394c01f22091c9e00f8eb0878f007c1e34717803e2922383c01f24991c1600f88b08dcf007c76246d3803e294234bc01f17311a0e00f8cc28cf3007c623466d803e385a332c01f1de1196e00f89cc83fb007c0fe4145803e051231cc01f1c3118ce00f93308c4b007c7394621803e42b22fbc01f1bb117ae00f8e028bb3007c4ec45d3803e348a2dbc01f1495168e00f898e8b33007c2e94379803e0de22c6c01f1365162600f89b08aeb007c4d744d7803e135a2b3c01f195d150600f86248a57007c3734475803e11d2293c01f1335145e00f89988a1b007c3ba4501803e262a27cc01f107905c600f817089b7007c2ec44cf85fa4dd2257c3e116f912b619f8afc89572b7c59d910d1625044608882d0895328e456d449d964a11e426f8b5888cf))))) (q (q (q (ReplayFast.packedGroup 6 0xfe40e6827507d6001c338829302ce191c3619553018615620adc3f91406073413a82930516001c615858d0c1a0974149828b037a280c0e682950406001c1fc88f10cf20be464686df205103e611580f882b3001c1fc828b052a280c149866b0ce219cc01281cd0ff605640ad827507d606140d382130e0a06bc2b689670d9e02da0d7c215000e1e4c76081b103ea12420d3c56f12ce144c1814185804a1fec003848108be11f44478c8d281601ea0adc0070cd619c40ac852b0ce6006431380b72222135c2db845f12b1056600386731406009414582930ff619c433583f90f72056400c944f2aba12ec92e41599406156414a80070ce6280c0128293281606fc0e683f904ea0fac62a80c30a22146c2b2888f07b103e611c8780816f0fe41498305015f280c012c0af01420fe405b8007039a0a5414582930cd619c401280c70efa15643b181f1078e168c4034025816e02bc0f780b707f2056c0128293015e03e43ab8c2311723e6c612882516c9009605b80070ce219ac149828b052a02bc3dc81cd01f202841fc847d090e05640ad81ef04ea00940088b7d030a5374abb814d1e2506160e683f904ea12ec23693f70e9a154a0adc0b7000e19c43358293015e1ee407c83f9003256240d384bb08d9009601283f9014202bc05b81cd052a0a2c14980070cd619c423e8159090e07bc67a816882b3056c0f891550ec6201c1d14025816e001c243847d0ce219ac1458295015e1ee41fc81590b96513c15e874d0e46122c25d89f50a1200943ee94dd036e02dc14981cd015e03e40f78b5b030a32a435e90230d560ea20acc0b7000e19c433580af0f72028429384bb0e9902de0ac854b0a7202da0b4c3f9052a0a2c149900120163f4c7a38d691ffd02de05780a1016e137c1fc82950526094c3c18a5d165a1adc092930c816f02bc07c83f9016e17bc00c851b0a9614e480381691a960fac54d40b7816e05662a580af0f8d02de07c83f9218e1d5c61280f907f20a4c8518753218502be2a481590526073407c80b7015e06bc80c845b1de906be2a481cd02b204bc18940af835e03e42a480b707f2001c0ac80a1039a0c4c14a80af0526216c1fd812f0dbd02de0d783f90a92001c0ac80a1039a0c4c4df8293052a02dc8a6812f0c8d02de1fc81af0a920734149800702b20284189847d090e077464c89bf051603e409784cb042a15cc1bb8b5b016d077664c9143097a14f44f9812f0ada1c2440541598a92001c33582930ce2099c2ba852b051606bc07c83f903ba1a5454a914308fa2b9435084bd0ada2e94586815883bb0a4c14580f9183e069c1589475111a30920d7c0a107f200641d987150e1a241c562801907f2210c2a8851b0a92147c0e6829310b615744c881dd05aa0f5c58240f980fe13341fc80f9003206bc62e81cd00e63a2c00385ef07f20cfc199872b011e170c0b686d903ba13620d7c0730a92152c07c91b90f8e14e411a40f9899a028403981af01f236a42a5832905260b8a194c7c700fe0fe43f5900c85c717a444b837519de19d4242914c81f306bc039807f01420fe40038c5d039a0ca41bd80f90bd20a2c335877d0272450406381590ec63c441e340f9899a3a2c17180f8865306bc03981cd18ba01fc26683f905160a4c8a187e12c0a2e9c3be815904ce0f741ce41af80e601fc26681af18ba3c040e682930652581452f8ba6865301fc26683f905261f845d3853d21fa154409b41af8a9206bc039807f099a0fe4abf854b0f8e0ca452f82931e7d0ca61fc829308ed08d603f84cd07f2512444793e51d1506be039854b0a9214e45809585150e01dc3cd40a1835e280c646854b065206bc501832b25ee596c050807f07f20dc411a8a6507b61aac56a43dba16a104420f841d217a3bfc21d90d0846b19642688235164e33a21b8c65906e10ca60d78a0306564bdcb2d8c8d014201fc26683f90cb20064af391b90a720ca4202954d06e332a478e8b27046a296a195c1af140628da166cad509a233a2050c0830ce602820d7c293052a280c0d782cd065613b4274847d090e19cc61794c32bcd0cae501832b039a09cc29080730a8a223a195c32b140601ca195c3f906561a5400c851b19110cae166838f03e22d92166c51d07f20cac28f869506e2152461182cd0bd21cfa166c32b07f2147c34a851d06e21524611873f035e14741958a0307f20dc42a4854b0a260454a24944f149e33bc26282cd059e3e4c58693990416190c983828b1a560f6a1b8ca03000e073403986711cca18dc644432b940606bc08a83f905160cac70888d72d110cae0d7851d140613b427494c30a9619cc2d281150a1620a449b87c705ab280c1fc8fff29ae3bd20d7c5150a9616bc0d782d514060fe4803832987f22bdc6a59259111e5124527860906510b562a4851483ff0fe480341af9406145427481af234e17bc2d286730cd646e41b841af940613a40fa8515173607fc29c94c30a9606bc537827318461f1c03883f9201640340608f47202235bc80088ff0dfa35e457c41af8a2a280c16a83f90b4a13a433586730ce2152ca6181f5173609d42858293051619140d781dd0dde0cac2fb873b22aa2d6c0c28d4b1ffd06be1fc8af70b06009c0d742d587f2145450181ff298614e452782670652305c60341ff83fe0fe428f82d48a2b14545018517039a) (q (ReplayFast.packedGroup 6 0x11601980bb008a042c28d84831502015407b828901a208540398477053e14242c48b74842b0a5454080330216146c13680bb090603dc06882891e0e015414f82170c16131c10a820d001616ac9958b74842f0a7c28d800b16ea085c21183ed1e621d4479743ed8eaa1d4c835426d84da3dca10bc3ed0a720f7c615862481ef02ec2a5851d006602ec14f810b01ee2a04241851b00aa0a542a48539036a01cc16680d1085e0d1cb2d86ab1f1e258410b842320d110be2178f7308463b72217d4650f4e0cc413684231da23e9437294f121ad09b680f87530eaa44da07bc10b0a3603dc28e8139952a0c2cb2d40f7950200cc241810b0a3602ec02a84471e0d015613780550a3a04e4185965b1e0e09b407b8543085d02ee54080330216120c646829101a20a5405d8289008a002c5ba8f010b1306f461583df0cc9160e2a38816819b40a47c28ed9206e033482b4573816e013222dc5e308b5159e3d0864e8acb126424b845f09d9154e56a84d51a09151611883b510ba20144e593948a83006438f88ca8a6300d40b18cc48a5749ac24b439187220d649ee42cd859a32a2078cd5b10d623cc43887ed10ce460c2f1872d0c7e4f0c9e2944501e24c92294c12d07d1145e7f6902b23ee1b8a28acf871eee3e0c2d98f8c8a03140432b84da8a1708f499a4509aafe3092282c5e5196513e627c83268a071474300900a89e7090448c44d7896a5512265d05505933b6482b8fdd20a21d3c2ea40bf8fb202fa0bec2c902f912ee26b84650bed12b61438f7689231b8c81987512061122e3e7906a86bf240c1af44899fb63b72243c3ad10c21fd4010896b26662ac2242c6e32036496c7be448186f6167cb14447d85a646e21ebc1970b3a0f5a23bced10846407a237c503076111b656193ab1505116e0e9874f03e910fea818ee108360a5c81f443ba59e47021f7c4ad07de2bf2212c8c128e900e68078039084a2cf2208c54b000d0dc60558ae8807300e47a34315a0020566767831506e205641fd851b04e6143c0d94159888a010413980730ffa120c97180630ad2097420881591ef63d1c0d381d3201510462a5856886e3143c28e84450a3609cc0d983710ad210421b8c53f0a961114139837101ee4f94208d2e300e50fde16995a8862b3b3c28e831487db13947b48ef487c7321454e8c830bfe31f2016c68300c600b21edc4db05861c1a1ecc54d18450f5e3218738831315442a4840f03120f5c198837706f60f8ca668b4887af15241eb43b382521d620c4c54900ee103c118837706f6015c1d9833f241e06221ebc00706d5015e1eb805706ee0deca3a81a717050f5e02b83b306ee0dec5c08a710aa22b8c03b8ae3221e057c29e8b9c8767153403983a90a9a3174003837706f61b1c1f68331069e0d542799475150a432c5f643a987420dda1d1c6c70f661dac2a0890c86ef0ddc36383f90ee50dde36387b30faa1dba086c43f216e0434a854371800e1f9a002c2c900090dbe5a086e286670e4c282415181960542195c4dd07ed0ca60048ea685f300fc99742e39a1e231a16fc3f905310b561a387a8809b052402642c98076164a15fca03258d07661d281d8857b133415f42b182922372060c0c11ff50976031969a827b166c09e421d84860872129d08b16b908e61448650806f00dc33f42358a62165a115c47f16f107d616f8d3a83df0b4c5fc41dd806a17e20e6c5e3259506fe9538ece836b1d1c0b041b188362e7a0d7c34f0c3500061a9800082eb01dc344416789ba1e5a0acc1490e91039605d9604816f068c1a8854b047605240e480b70a3609c40728159091211ec0f881eb069a55e41bd840f09da126c2668331050e44eca79815ba30245f451e898882b3068c05b827101ca03442078351034602dc28d82710a96056462e8149047607ac0dc81b506a23a8c1a682c882b3052411d81eb03e20dec05b827106a2146c0d183310a960d34abc8ea329e50396207854b09de0a5c4c040df89da122423d8f97099502de13882630346103c2a580070292163c64484ef09da03447cb84970e9212c46e6408397661662006c9f50eb9001e006816702b6001c29e8a5e800f056c0b383f902b20064149830b001a001c13381cd010613346468175295218e2041c00d0a7a0fe40b3808302b600342f4826722320a4c00c8159289e497405b87b9116e0dbc18580070cd60a540e6828b01be06145a3874124fe13b407241a78ffe2ea20b3c00d0a7607340ac8007001a01cc18986710cd626949fb83d681bf056414a82932815031e06380de82b714ec0064159800e19cc057400d810602bc14983f9001a00641858083016e0454003866b14060a5414581592816030c120815b14be181c2e68c2b0ae9056e14983f9001a00641858083016e04540038a03039a061414a940b02b6196c338828b02b2059c6158b75114d056e50181cd010632342768a1301cb0fec1e48e6507b1003650181cd000e19c43358293052a0a2c169808302b20fe413a83eb281606140728c8d09da00341e4846f03ea0fec29491fb0616381436783d72bf5003650184ed052a32347a8829305a6223c81483fd203201ec006815b1f0906160ab84ae81cb0fe450181cd04ea001c338866b05260a2c0418159030a086c07280e70cb61c1431c81bd04c20c2c1818d590d9e1ee430841859406) (ReplayFast.packedGroup 6 0x4e4413b82a1049e15741c541bb84161544580412b950e08dc2d092d5183a2d9460881bb0255082e60f820b18461ec45438bbd01ae4334106c54d00e5082e4e88c1e83f31eb4a3581671839038601982650ab209bc88c40a780663b3a052d241253a002491e40178a8e005a050c65d1f99005e2a5825f0142519405380170d8e1b545c78b2d165e07fc42e85390a3e07e47bd84e71815028600b86bf0da2028405384e90a4e1ed4363854b0daa0d5c19083f90d52097cb1486a704de0384004843523361b6c05240e1802e1b5405383f90d52097cb14827106de0e0a053c0170da21afc36386d50a9602843da8745053e137c339938f00320384137835726fa098c18680a70dee0a44143820300e634d4072849e82d33b2c07ecfb91fc619747eb40e58c76511428288ef204a20dc7df40e1802e00649c78673053e1b1c36a854b0f6a097c3a280e109ca352c07280fc823721ac4798fd3288a403a07ec0190e8a09d47ff875f0522184410181ab0c6a4004493900e81cb01c417c83151ffe4df47bd803b05220a1c7e98f47142e46c480740e1802e00642a5825f28ca19cc05084df053e1b4435f86c70daa13343da80e100e2099429c8c510dee0a4424b84531ade29941f780fd0a59038600b80190142137c14f853904ea492438440a78a72527c12940a5a8ca2e3c5968b2f075a128442e81f91979005e053854b0f6a097c072801701c215240528cf50f8e05a2052c01728ca19bc50183f90c2e5624527944f116e1d8439b8a7d18461f1c1fc81692002179c05240e184be02842a580a701ca1ed41d0876f0e6e280c27480e10afe14e4334811b0ad616441d483a114060fe459689f72c52297403b8ed1061616c4a5f850c82371ed405080a701ca280c274801707425ad42bf853904be152c2c883a907d6297c25c811b0a46097418940e5814e152c050825f01ca13842a4853928ca58e42668b8f165a2cbc0ff885d03f22ab465e912b18f503960538e690141029e05087b5053e137c05380230ce6590c1488f70814f0a7c05386730429029eb2180a109be0a7c2a587b504be19cc1d095630c863dc2050c0a104160a7c91540a1841619cc1058547260e08349cb829f0f6a123c24c82b30ee23c143b980a7145a2b44399801903561004a4680a101ca01ca050c20b272e0a7c24c85470566123c05387b50ee228b4983820d1e0a2b443b9873303561004a4692d304be028400c8c8909c908563da8d4d262a148c34d8bf48417097c5c780a1260e089411f8b2d0a9214e459781ff10ba07e465d41ff855a333a0fcc15f100a52440968c108347086c2e740a18f6a0a940d189c7140619cc3da85ab041a02843378a0307520e841fc8897062613c468d830b060a1dbc12d8115248d068e4e3866f0cd2280c1d483a10ce60fe42aa87b504be09cc9f685ab041627dc382888f186e09743c140a182c202820b1c1d320c504e6232846b09d5022e06482268067112c0fc840f02c6068c0198a03088a113c0648fa7010a022c046826f08720994144829103fe48542a6813883ff407c8338fe30c7641843aa917f124e23bc0018d33230609f44a996168347113c2228a0303f2103c1328291034504e609c87c683f3112c2228a030932058a0d1d37d20623efc81786e307e2239c4798a2b205905fe1698b2e82c7151c046854d199e01c459689330f5e0d1477c853b1975051e5978139925a03fa085c4b323dd03a6288818c8143280c03dc0e90216051c4fb8293014204e407482950516042c0a383f9000e502c803807b2bf60ad486e4147911e148421941398a92001a085c3f90526028400c830b01d209cc3f18072814303a40038293004a02841bb85550ce619bc085888f00320dd4ac496b52401042e4fb802481d303a41db800681d30a4c07483c90aaa0fec01283f90d5903a61fc800705260a5414580e9004a042ca778139061609740e0831282730a5414983f90dc2163460690f904ba4fd4189410b87fa0a4c309831304ba3d44814838f0ac202547ee40e9852a0fe40038293028e03a42e586130c16183c46c82750c52365412e830b1e4903a633481ab000e1ed41498d1a8067015421c90370066006402283fd2052103c074826f04ca401c7e2801920a617ec04f83d110ce459c11695d91fe60c3419b833d22ae05fc7c240558066147c019801920a63e14085813900a9042e031948d02f6042cb108f85079200cc00c83fd04de401c01e81f91f4604048da8871100204cc170916c82733e141328fc502160f24019801907fa414c137903701ee0a44803901905c20844186830f067a3fcc92d8b47209d042e022902881ef006444740e9806a3b64019851f2c4101560229029024a588430b888f06c640da019c03300aa144c8274055852a415c345825d20aa0154139905280ab40dc1fd83c907721c0c2fd8b8710ce32b48bc403380aa00cc8144055a0ae09cc82985df1f0a0f2407b89b710da21a446f87c100aa07fc82b80e920a903de139803d081e223c03181f9291a3e8c0d185510a7e067c39f85bb14de0a3c5a140e99f0a26dc43588f3123a414205dc1631ae90156172943f0dfe5a8a022c51b006700cc0228a8120ad00ce28e8045150200cc24191871f0a414482185e30e9e03a48ca4045852202ec085851b0066120c54080450a3a152413888790271))) (q (ReplayFast.packedGroup 6 0xf3c7ab4093845e0fa44ae80eb01263f8c7dc84ff0cb906a67eb902d20624bd47a541919f9e40cc96d90688163147c28e8011073207240a6801305260a1c148812b024a388410180b12022034c1548d430d0e402c7e98153032242cc7af86ab236106460a989832165054e7678203201e535c0788f4681a70c6c17c8561012a3f4a058c14d0f8e053400883730162099c0a0839903ca004c1498287052218b4387871b0c62152406980a3267625e40d4872f08c612cc84c94d91631034e095813b22b902c600881e503c20534009827513c21c241b981411f4602c42a687c681630dec6a589bf0a9200349158684802700cc4fd4011829a04ac058851f22860044038803304e6063c1328a9704f600942ca829904720e749948315201a359c0394011816204ac28f9143022a053400980af0022099c13080d3051206440a98e3104fe0f1a0a9c115015e099c069828922aa08e40a6894d161a0e743dc87990c5e054c15788e081a70a6406985bd256108e611e8289047217449d74261829a02c428f8013015e04ac8a1851d022a07bcab18513097a0a640448ba50a8e01cc13090bf00524c0a130d45515b61262044d39922d238f422c4013802e001c3b94011816204ac28f914304ea131428e8115029a02bc2fa801303de558c0088298802702c4095851f2286147405782750e12045404482990a2612f463880730a8e066490d40118022004c142826084f700ccb4440b18a3e09ec41d851d025609bc13883f90bea09ec0cb829904c6053409285130282054c0c891551f4609fc0588283217e1c9c63286b7165a408c80e90210cfa11ca13dc27104de1474384807307f2053428f87730a3a09c42fa85130c86098c13785471bbe42741a082dd273209ec140876684f70fe408a827b05860b442e4829921a61c5c27542dd861a190c0958b5b1da2407c16e8d430b9609ea16ec2dd0cba3ef21a0c14d0a8e09046ef83f90a3e1dcc289851d0256084c10d831d02224eb414c8199134215bc4a34139827215b213dc115050a0b4450e419992a228e48694025800e005c012419196c204da0a6c54f0a3a01cc0a6819b0b8905360cd819d025601cc0a68709003204ea0a6c19b033a09d42a88073022a513ca65854b033a4a743cc819b029a0644276800d06f21f120c8c66d157e53620a5c7c3267504ee0df82f9082a349ca6b82d91fdd023e04787af1746341a073c4310559023e5a88d050a76255c67c408b8e12103c29e8dc28037152c266807b003609c41a880b72c0a04ac1c481a68037103c84c827b000e006c1c784cd00f61df40d380e70256022c19d808f0cce1ddc09d888f2c0a09d45ba89412c020adc535852708c2226c33c413b84ce0cdc02d892d02961e6433c408b881e4264003801b099a01ec744833703320644045813a81cf0d041c48d508037103c2a5909904f6001c1c780e7003a006c00884cd00f610bc06881a708660ff40dd87730aa653045228c5502550ff6266807b07f910ce00c888f2c0a3bec1c4830f0ab910be207854b2132001c266807b09310ff61388c88871f103c2a58c8c839b125c254829880f7152c03d84cd00161474003851b0ae61dcc0dd833106a21a3a03dc51b081e01ec005851d066e0114207854b0a1e15cc3b983fb07fa07341c78f6b07e22aba0e6c1a71ea23ec4893911d225200c40e643fd9e523afc0d343fb87f6069c2118eb887f71dcc22b838f17610cde138833687e32bec84c43ed876e4de20a7c14f02550e2e1c581ba87b322ec27743b987f6291a1dbc007055a12620b9c0070ac905be0b781730d823eca1d4c39302550e2eb23822c870713a4537888e86eb0e7c0954371917604aa1b1c3a1025503360669006867b4df428d8d96800b0bf417d82ef20d23e2c0028ff8866f00640dd432189da3992189cf4501823fd44bb8ff6861f0d44095430592d220ea181d51d0dae147411242f9a5524002170c4ed157e291a159c6cf02550a9628d82a4855b13bc4ca84ec854b14740dd42a1860a450c095429f82aa04aa13ec91713d109ee68184d515a5097e09589fb286e094c252827a84a7122c807407f8c7204aa03dc07f00f508fe28f85f4845b0c0c16d812a844f195c2fa84da844b0c1c465812a842f08f42ec421589da117c277420ba132117c64641f9897e0dc20ddca9503730c2c09541ad9cb604ae0d68a870256005c61280730372308c0dd8b0100ee07e460c879b101e2d940958017184a223449b8c1083f314e409541bb8a9604aa0dcc549025506b62a3812a82d709fc7d1412b983e05ac3d6812b2a16317460884cd150e08dc00381fb057e14ec60e8b65183206b4a3588d50372153c58041b9950e057c22e8bbc82d705ac6118377184a04ac62e8c11099a06ec1c681b88377308c0b58377184a04aca858c5d1822133460f8007037649d20b5c12b18ba0f6460f87b106f62a1c22a816b074a2d94095950b18ba304460f88d103f106ee43081fb057e2d944068c1c82d730940958c5d182213340b581b9857e2d920b5cc1f06f615f491b412b84162c0460f816b184a20945b281b924ea2184468812a83730dec44681b912bd05ae0dd820b1602307c3d88a87046e001ca3a837b126a232446788d5105a1fcc43183b506621d340b68bbd25ae234c05a807102d6560410a9349246908565438bbd01ae) (q (ReplayFast.packedGroup 6 0x403c7708f591f9a3e347f2905d015f0254966409f84e2006428e8273008a44ec03689df05a6027c7598ebb011e3b7204fc5e304e61474022913b04e2006403689df05a6027c7a38f371e863d4c18b8183048a18ec1df868b02121be4099842729121fda04fc5e304e61474022913b04e200640dd806d13be0b4c133809f095a3e1c7c4874f11ea364a04fc5e3011e41647f08245012a402c08483bf062e060c37c8133085a1fdcb0587ba811f178c3a781d312ee46c47ef406d8a3a0064138804504ce09cc1e4812b004a06ec89d87a304a60a1c03683b909fa4614281850f00f2178c3a785150cc60b944778ae7200a3cac7a340799f1e3f3c7ad904d20be090c02783bd066901b6036842704e2006428e81bb050e0094095825304e61e8c022913b04ce023c03c82e51f9e3d6c7f380f323821f64a2340799eea12b479b804f219e470407984190fca3e043eb802900f205ec08b408f825601146aa90111e8e3f4c07980bd0e9e140a036c271004a04ac28e801904a609cc022913b037608942f685cb0c0601b41ac836507360da433088b70f7216a404787c7142e3d1c8cc8fd2811f176c94b406d8c0a22fc358406b825a069a033c5070d05014e1bb87b30d920e6c34f40298c62099c139880909b201ac87e401380261d3c3aa9022802740743a890648023004428e8013000e00a4073843109de034427684b9008613cc00980070a3e00a4008843109de147407382910ee6034427684b10256067415084bd0ab62e92014c013000e14740958029011e04dc0ce854f0a3e014c91587730d2a0fc425e40538052023c09b801100ce291428f854f033a01b403580130a3a04ac09282b12132014c51183670295023e28f801104ba023c0ce854f0a7e43f2047c013000e1474047922b050e0dec014801104ba0f940958125165a2e3404f9029015e14f42a693b11912132a057cb2d015e109466440af8256027c29d80af28ea332a057c343211a32ea04fd0990a76153465d8ccf02be4d341a191c4811f00a400980070a3a004409581250a3e014c021808f0192123c1e681ef048207e4088408f85624aea029c0070ee6126402990990a9e14ec03e4053800e1dcc04740298026001c28e80110256052442780292132014c0109099000e147c182808f83863342010cb2d21320dec499833f0d0a008466a848680a70a4402181df03c6065c062805312a64522014c54d0a7614740098007109e05240928b2d12662cbc610885d100a00a40c3407d965a1adc19f807d0053057c65d40138a8e005c057851d0022004c2d285a7005214e404780d1217e14ac16b8200811f14e42898013005205242d385a5002e00442a4812b024a079c1e293bb013e01ac3c68b2d18ca1adc597823103fe19f4047409f82820f1c36094f716dd00a62d380110a9614e409b840709be12e448c81e100e5004e00b80af0a9214740958125002600a424c854b165a1c9435b8b2f28ca07fc33e8539011f217463d8aad100a575a014c043052200442a4851f0256152c29c813703de0fac20583570c1e0f5a009c51d002e02bc427823d0b561e940a48549024a2cb4597823103fe01f442e815f100a14e463d95d7155900460a6812b0022004c28f851d0052023c117813a811f00a40a6801100260a4428e82030526147c7108513050e04ac092808f05f206fc18d83d110ce027c7fe8fe72082417c04a89d2813f0be471083d10636027c16c8fd101e2030204fc867113a5a147108251023615ec069408f829a0044009808f190209c4198909d0a8e024e2668532811f04940088293029a004c049851f0a3a00a4198827104c602c414882031c420a1c91584cd00e615346ef8547061a05a4124812b074e023c6f886ab078640b483089c1013d02c60c88ee28053053404985130a3a147c008801305260a1c1488125055204542ce80b10b22042c01481531b7e081c13090bf04f655eca6184ed06ae005c64383a684f7053426f84b30002281a130c12b09de2e3c00b854922c60f8a103c115024a00441488287029a0a4c00980930a3e1474154802902a62dc4131826101621644266859d1c42377c2a3831d0a660c3410186b502d255ec10382498e8a03940d2cee1014340c4050906680530044149814d0126147428f82610bea042c05884cd0b3a0454a32813700260a44198802904ea42fc229824914ca14b46a581a50d6a0fba124c36b29860e9c230824884c3042c058814d01261674154851d0a3e00440098293050e0a44092826704e211240a98d4b00522c141b5862d0c4e1c3c38d90bf074e2c941ed4153a0223f4c0a990008217053400880130a3a042ca6b822f84e21c22085c0110522053404982930b3a02c40f090bf00261474101851f1c420a1c384826702160c341178d27047201a2085c0b1029a024c321933b22d22bdc085878e847346d4433916703ca1054aec8ec883cb3f640f2903a845f388469380691fae40b40f2c74f01c9078620784cd00522cb427780170a72152435b8a5d00ee1512058c14d0126167415480110a3a0dec0958125245600a41e0885d107e0ba2049c14d0022004c1498287052204940e480b104e2098c28f851d0e12024a05fc0f3017e5a1a049c20301263acc7708edd1dc63b4c3968eca8127388419881912c1606a41e8942b094e21c43f680931e82) (ReplayFast.packedGroup 6 0x26e0958097008a4df4002840f061e098c04d82f305fe02740be80bb817606067c5901f1ff20604830417d82560bcc00ac0450512144400a409b886204ac022937d081e098c04d82f1105e0a240be91850396004c8d7409b808a103c04e809b013302ec04c41a78bfa23f40d88b9510fa21cc06b87df11c625b4633861f18ee1fc204ccf8b20d209b404c85b9124d026e09583090552011404e843126fa519413183311da63efc812902f0922582c1dd8289011a3f5c14d863b288a23bc439916701364ee49ac93b2812f103c13181bf26fa080c04b8103024f03ac05d8f571dbe3f2c408905282073d647708fcd03c24152075c1df2051025e0df8005081e04ac131833101d60bcc17f809720ce3d647708fcd2062049c82581a70531025e218820326fa103c08180bb04063b4c7df8fed204a3d2c3718f7f2c16090c08383bb03a20a649bb8b8f012e137486c90268207103c7ab8edf0e2240bc77b83e9171e3f8c04b84dd21b24122075c12b037e080c00280eb05e2040c83390211dc241ac06090310387426c83141038206070c20780ba83cf3fac81189d72039070e3b98f4b0dc6124481681d71761040e834902f1ff227b483040eb8862133409581bf04064df4002840f061e0d1ca3282630662070c8338f5920423b847c68fcd242241ac81f907b2062497c10880e3285603ac08141c38386080c14c808d04ee02ec09583091da640947a590330dc612447bf81d127e244cc8158e6727ba50cc1ac851883873d5c7c59069203e1abc81741bf8a3604ac00281bf05e244ec6cb843d00160af428781c2837f10f4215812b000a42741844005852200120becfbf1fda40bc819858b205a409c121868d0e9e0862002c12b04c60bbc17d82fd037e04ac17d913b05fa0bbc2079613000a05f405d81e39efe3fb47a5903308b640b20dfc287087a10ac89d8d97057a06fa00ad37d1f7e3fb47eb8889205e40ac2fe835b00290786408903083bf3b4c7df902f09ee3d2a0e1cf511f0a07441c2417d9eb23e3483580c102fa40c20dfcb631fe63d447e28f8520aa3f743259036836b463c7ad41ad9fe63d4482b8f8520aa116c82840d9a03e036424241a7a1c238f432a84dd05c5068e3aa8466833b40c40608f8d0302418a0cac6e31efa42ec7f54005a0ce001481740b9817208820c8d0d9054d061e86d829d05360d720bacd21165905c6596816b80ee2aca035c06b0e55031e0ca95790342088c1fc842b052e07e429f8c910929012e14b83df08562c94844840909b61cd402592088147028c4148881018d059e2c283b482cb0aec0b540838b523112011c2990ace008a023c0470792141c033823280470a64185885101060db4329825b25d6008c1c5415fa8ea57ca0aec70b068a216477784aa82a70064058414d815a0ccc87d414b87ba42242c0848f17e50526275856281571c641498499092e02ac0d085a704f20fb42ac40ab8012144438c84cf05ee1a64a8781a303d60d7c4ba84b5015611e20a0c32508e9042e229837b04160e4c1cf83a1246e042a08fc3b7096214bc2d3811f040104ee5968b8f0d6e2052091c4ed000e018c02e826504de09cc01f87a10a0e16b43748ad118ea118417381230ba62b1c3c5401f89da52fca1b8171003e196c23782e681db01c41e481590a42005c28d850f036612541ef81b508a612ec07682cd0d8a134466e88b50d7104de3bb80870102099440e8d37248224b43c8879905ee07a44a7822682670d1458a838116a104962f58f108247001c1db84970dd211842cc4117896a125a088c22d0d3250dc2768007076203840888d3f2a3a0e2c23f84db0a4e0812088c4ed000e0ec469f80e7092e547436184b505cd042e0d38553221a22d463540f18c5e205c07f82b902c9034e529812a8187048c1d640279b3e009a057c6d50255027e1aa86cf0185023653c808d17ca027c0c4820c813f02345f2801717be027c0958a7902222f8c069837b015d034e0468be5002e2f7c08880f116aa15cc06940f197c602345f2801717be044404f812b14f20e24057d55b01a5027e00b80070d92042c088408d815e2f7c3a2809f011a03c457987ab14f2045c5e086cd025604941064117811a03c457987ab14f2057419c92c3041902be08b80af01e31d142a880f10a962f7a08bc54917c502be57985470a7201cc4158bd8813f2f942cd8007178e045c53c89b9137a2d5433d84cd015e135404f8bd0822f29e407887b117a22f1c1c088bb0256045c09980730aae2bcc19f94cc826704942a88af2824b4e1c8eb936c822f133426a82bf00e504465f1811113a22bca088ca79099a13540578be317a201cc0b38bdd091a2d542bc92230359042e08580f106a25872085c6d501e302345f240bd80223dea046ca7917c602345798345182a27440ba83f317b202bc039857717a20cac5ee408d817a02341a880b7025601cc4d1853b17b102360a4823b046e03c45e0816d2c9e01c40468be900e603549c584d5239903c619d893901a7153c03940bd96aa166c0038bd1104a133426a80af013f027c03940b1802206ea057c4d317a9027e949838d10c220340fd8bdc80db110c00c8045013e3d6c133801900da0b4c28e827113be143c04f8f8f04e63b8c8088fcf1fce02bc82f409f8a1e09c400c851d03760a4c03689df05a601141338273013e)))) (q (q (ReplayFast.packedGroup 6 0xc169840f04c6004408380610a9e00240754061a6fa44ec75d8f751f1a3e2c79b8f7f079e356a004c07d0862000c1698011020e012400482630a9e377c2c8831d063e0b7c054869701aa14440cc84e700c2186206ac0030bea1dcc04682d30a8e00441988a31244e153406a82770a9e51948bd81211a9e0db42068677054620b442c816680fb10c4004810700060b4c008906d139e4df489d8263081e153c29d8ddf0a220f44186886b034a23cc16f807d0e8a4bc478286630c2a18d40d5407d820e000c0cc84e700f9002600182d30022098c083854f01ca0024075c49909cd039675d80619eea3e2c96d8f7e8013153c218800305a60044083937d01d6098c2078ddf0a8e153418681a501ca0024030922681cb0b4c186859100220124143913b074e28c41ac82c1190e31a432d9587129205a4072810f002a06d40969198821f2d3c07486ab0f7a40ca083c00305a60044082c43d057a0f5404d40eb8006098c082854f050e4df416980112276103c0608279061a041c3a281a502d2039431d8431124e03aa083c2d3002244ec1d38359034a00140e5816910ce1ef48b3941c81830b4c4c494211e1e46040608d5b0e8a219c1d3918328d1041600182d3002210f428d82bd2a7d03ce8318bfd208d03be769902f20623efc7a5902b1fda409c1df8691021e0872074ceb31e824e6c7a540e39da23ef41e783d081bb1b745af4005800a3dfa060d4211e1e282c8c040ad9dba3f249cd902c813307f41098098813741447a885871f09026690c83a6800b3d2c81693531fad000e137812b015a0bfc179800506a6000c0e481f1008a4df404c8c89013502660958353000602b417f8005013201cc1b783d9002e142c50791c6815b04ac1a980030132001405680e302560d4c001800501321dcc05683471b0201cc3848155061207c46638a0f151613a41ca84b711d102fe9be8126813304ac04c82ff05e6103c0028353000607240f8804526fa026e0ca812b05fe07c41798a0f05121b54b5b91c6813304ac1a98003068e026c20780050392098c04c90671dc23f3482a906b2042418c02780c12062011405f8f58813304ac1a980030136103c002826301ba055404e81f1013205f206ec12b06a6000c00280ad808a502a04dc12b06a6000c04d843d08620014131812b05fe5904663806f03e20bcc0a880c501d1026e095843d081e00141a9800303920d1c04d80ad20ce3b84835903120c603067b1875328861a3434588710182417442a8390815b098c002840f02560d4c00180ad013502ee7698fbf204a013c0d340ad868e10c421e8acd017602b40cb8cc72c8201bc14486c1037a3cca056c43103e22d84178877505322ed471e895119a1026e37190211da2408c80e8083806a0bb43a785b909e900160958353073e000e0028083000601140714003813604ac041804526fa001400182f305fe01cca81836f0e1202b436a8045013a0a245ba82810a22037428b9185084214143aa8edc8007020c002830f0b22133404d812b008a4df41a385f50ee601cca81836f0e1202ec1f28289011a2dd41ac81bd185607140bc8e3710ca148c178882f0c7223ec28b91850802100c331850510be23bc00191171061026e148808381360014071851b0136001404180e3991201ca041c09b000a020c66b8072810704ac071800b0136001418783470ee602ec0398981052e2dd45a884950a3a260484481f905321dcc18485d701de2adc15d83fb046a05e404140e38136001409582ef05f602847ac8ee119ae41547c680f302c629b2050d13b0142038c0d6842300e5026e002812b01360bcc17e851b00e60dbc38480e7002e041a056c181205d026e002809b015a540c03940ad8256026c002830f068e041405682f10ee601cc1b7870901ce041e14c819109be41ca056c073015a0dba082c12b0136001417782fb0406078c0509613084201ca04dc09b00161dcc0828f5920d6418c0eb86a4820b026c095800b061e00141a3851d015b1dcc05d807316ea0a646c0859102560c240568fa506da09f407781051d722ec2082c41b00ee3f6c7a690410fd23e02077cedf0e2201dc53a40bb8ea2469204dc12b1b2e0014187946504c60bbc17d913b01363d647e6906b01823e34831868d020e074c9de81f524ce1fdc143874b106602340c38fe4813704ac1d0913b099a01cc05080e301761024143918501362b5403b8b5081c744ec7718ebb1d663b3422d8edc8177028420d8fdb1e9a41047f7845b1f0102867ab8f8b20d23fe422d90608137143c0da8015013601e4832409b8e9e0c4c7e4892f0d1a091a04bcee30e9e3b7200acf8f0e9e3e22002c30f04c604ac2078005012e01149be809b01420bcc17f80150176067481040bb813a103c05d40a1808a5194131812b02fa070c83390211dc2415483581bf1f9a013c01a906b20424df409583091f1a0aa44db8871014250ac07188010fbe03bc08284fb0c79070e0958263008a05f49be81c305e20a2416483cb10da21ac00988df11e62bd40f3897b20d1070e04e809882fb4df48188ed31f7e40bc81484910bfa4d6c473828911e651147eb409b8256025c022937d000a103c218809b20ce4084770903f206205f483582f305fe03047c69063020e075492f417d825640840be8f8d037f0bc40e180c082fb276c43487c11d69) (q (ReplayFast.packedGroup 6 0xa1c19e871901361be40e484ef09da11ec24d807704c60d3c025801b0b0200040ad401b85a6550424482cb0d0e006c7b2404b9d66025c5fe8ed68037461420d807913063f62007c00b000a002400182d306ae098c04d800f05220a1c1cc833d0ab205dc37a919b22f614dc00d82ad1911006e2ac86f502ee0b4c1cc917b0a6e004489d83a50f720dec0e48aed0a3612bc1ef80a3003a0b140258e6f099a01dc03a801a80ef3e34831905d1eb21cf48254075812e06d429291b70d56413200dcd092ab23412007c00300120014005809b04c60a4414382d30022242c89d8399002e0cf41ab830d06f6244c4ad81b71cf2003c28d84cf0a2212940d2870924da03bc8c287c8801f14e416980110036003c291917b1ac1006e00b84cd19ae006c027cd0916a220ac67c401ba3e2108c04b400f8a720b4c008913b0392006c257800f080a137c66b8fdd08823d4200dc50f05a6004448981b7121608f400b835706620a5caa0898109120aa418f89311b0212743438585075e217441f82eb05d228a421f874f1a122d448958ad48017001400480b700e5001600d804f06ee001400182d30662002c1b7854914d23e6c3d8818b1f49002e00d804f06ee002400182d30015013e00d80050012000c169835704c601cc02b804f002e09042ac817723361dcc28d87090232322427784ed095e12e41ff87d080d713bc644404f80060024002801b00ae013c046405785a60042027c07306de0b4c027851b0e1246e464484cd0b22015c07380b501c5015e644836f0a7210142d2820f20e5013e1698a6904d601dc7d2401b80060b4c008800501360024001801b009e01ac3a281890d8e298c6cb8057025a3aec7c68075052204c4256406b809e0d3c00182d3050e0a4402780050036090404d800900d6322438493bf0122530c25b800080d71c6416983a706b214f438e850f273201ac1b38e9b160e2e94244406ba3022624aa08ea30812530c8be849b17e1013e00d809b06f60014004800305a60cc41ab82630ab2466c1549465009e0b4c610885d107e0ba403595591bf9006e04d80050012000c148828704c615241698017074e0d5c00d8c890e1214e42c885a50b0231a4723820f165a05ac09d401b85a60d5c1868017074e0d6400d807b002e0dec19880c310ba201403e8b5117621e7456a407d8d56013e292804f1d7501ee8348ee320d63f3c7ad8fe7276618ec413921e809f2d3c0968bae803717cc04c400580060b4c008800480173bd400586e31da24df401a807c800b01ec0028009000602742a8853f0a96068404d87091912006c1b79503069a13bc27684b90b0212c448180ab0e8a1dcc24b82090512013c83640ab81f20b4c518906f1f360eac3ca8397239641b204dc00900e501f6131807c80f7001400480030016146c03d877323d1001600182d300220012030c3a727322e9201bc0f31ea900161a6800900060b4c2a58291050e00140f980370a4602ac277806e806f0b4cabc890303e6152c0bd851b018e45a46cb8073130213b425a8489174a1d141cd851505961a1c51494cf230a198c47788f7231a00dcb3f939e800b152c148826302f6018400280939912039c3844091813a000c6b0809080c3152c004800305a6011428d89891b2e3c3c05084ef09da11ec24d917d17fa0a1c3a29181074e0d643e5400580060b4c0308287000902461488287018101be84c809a809f4614282400984de0022007cacf1f2e01bc10b40098012003c068800305a6153c2a682631bbe0c340078045002202749be85470a76103c198804f086224cc5968c21199e288465d404f829202ec24d80eb172a3b247df94292865003e00182d30a9e098c2a389331bbe0c340088009081e4314007804f24f607c435a8951099a10c422980930a22098c05d86a706f6000c1698061034a4df489d81c906620a1c1d2839902d2023404882a9094a0bac0808841107e02b43fa889310ba036c04a92e701f611b2048cacf1f2e01bc9be913b039206340028091025202b205dced51f8240f432e9024815b09141dd80ad1e2e077475940ad9da63d2cb0587588127002400182d30022153c027927b04c607c46ef830d001e0694913913b03920b4c143839902d245ec4c48f1703c5013e00182d30a9e098c6ef830d0012003c0d280112276103c05f843100060b4c2a782631bbe0c341988009001e151c0498450801f0b4c008913b0a8e103c215843d0a360af41ea9037165a4144425905720a63f1476c90550c461d3c125800f128a3054666400584064df405680e90c823b4c8179031000a3fb47df80370556013c41082548013000c169840f04c60024022937d002202746ef854f01aa0a4403e830d034a151c1988289011a55fc3a286d10d7e039415480bb021a1c5c31a80fd15ea3b4c40d8fbe81fb3b7c27a902e817701146ef830d034a004404e937d081e02ec7e28ed920a640a41e783d281773c1435f92f10da21d142888045034a151c2a7937d016a103c21886f70c2a1e1c0d585010c6a04e423f91f3093603ac28280ba81d73f2c5ca903c81cb1d141698e3b20da490c57a8b7281ab000c00482d30022103c131804526fa02742a785471bbe0c340d2829100fa09ac9d4854d016a0a2404680fd0c7603543b980e38b0a3e6c09e8a6881ab1334495817c80fb407c07186e28013) (ReplayFast.packedGroup 6 0x112421b807501fe1d9438383270f0a174410d862100fe151c2348817001101d605390011e8e3eec40890068063001400c8039000a0084318806d140638843d182870522099c01887f90262103c0bd84a7086e582a01cc0050032153c0108225000a18bc318806d1406038c09e8267009200c407f80ab01461cbc3b4864d089210dc3418583019900c620780a7201e40047e98ef71e8d008613880058a9a00c403a80210a9e001415f817e800b01d40108a030a9e000401c808504ca001406881470d8100c60108a030a9e112c0988038800b280c00280c300e900865018001006600c4002840f0042280c000900f201a17740028fff006600c403a840f087a015c0589001013a25a480583d105121d5408d4075806602d450180750a9e00140008131081e008600d8020816b112c50180750a9e04c45018001000a153c03a8275049e023426694651ffe030412c8105016a0a2407d80ef1ef604b42a38f9e81df010c07980ef25e20fd207dca6301ae0c4407d4105940600142a78075000209d40608259053210f42c88057016202f402482db0d32139c08684dd023903065018001000a01d413a812b0512015c05882db02a20414060416987ee0b6a095ca03000200142a780751ffe3d1c21e859100ae02c405e82db07ee03f40e88b8f09ae125a03ac075025500e601c812a806300c4095401b85a6006a030c2d300c1037616980dc82cb05940954023804604aa0a9c2d302a505360a6812a82830504095410b821604aa012c2d3004902261698088817b0b4c05e40b185a602c204fc09f0255048e091812a81e303c40954111822204aa09bc1370255059e181812a82c70b4c12f415d85a6095a0adc1850255055eb1d812a82ab424c095415185a60ca20a4c2d313f5050e50d812a827f1f34095413d93be04aa09cc7a1025504c616987c682530b1c0954127835e04aa090c61d02550466b36812a82271b24095410f8e8604aa086c2d30645041e535812a820b0b4c6f14101923e04aa07ec2d322e903ce169864281df0b4c08940eb860e04aa074c63302550396a8e812a81c74f5c09540dbaa7604aa06ac3490255033e1698e9a81970d2c09540c98f7e04aa063c2d326510316496812a8187502c09540c185a63a1205fc475025502ee3bb812a816f546c09540ad85a6543a055c2b90255028e15b812a81430ad4095409b85ee04aa04cc2f50255025e0a1812a8123055c095408385a60b3a03ec301025501d601980398a9e0014000803100ea00e40aa8275045a01f402280cb018a05040ed4075800200142a78031007209d421e815100ea287403e915501fe18ac12c90f90eea0a0c11f84da80fb25a41854075827e0314116814101fd019624c82208073019401c8289054a0884289819880cb00e41448275054a0234169840f061608b4b17806503b61efc71e85110926120403e40658092093c2c8807500ca059203acb7500e900e613a8a1d007203fc1108259019218e201cca1d2c5e08b41858275054a093c04682d3081e00e422881db05aa0adc288807d2c5203240678efa80fb3b447be818301b101ee5ba9018807302d426680ff05aa2dd401c89211da100e6a328a6301ae03ec3f7882d24521de435c8b1506fe4a92018c08d000a103c0008ecf201a01ec1448f47006200e480040318062403480785dd085610f4801897d200d01ee807900d1d9e103c50e80b5008a400401092c10a6210c4801807b03b203442a384eb0b0a126c4a181b080f7287402290012582403c7ff840f00f620bc0d1900a80f7287402290012582403c7e9863b081e01ec3a2892680f72874022900125823ffc6c08b7513ce1fec02290011ffe103c29d900b0456068a00dc51b01610016019800480231c2c43087f51126457c9738a6315723ea45604005800a00041d18001000a1d1414882870742004489d801b0a9e1f1a00dc40f201e3f4c035863b087a249c80040058a9a0a1c148800505a6103c000807b26fa153c3e38fd3017a3d1c00d9001012a14a203dc0010792146c21e82bd077101ae767900d201e3f4c7a390070bba10ea002c54d02560014180800104ea093c1bd840f073e0a44046851b0a9e01d4035802080eb133403c84e309ba01d43e9845312a101e61108a17171d01d6a3a8ce080374df420780210862003a002c12b073e000413a824f000a153c28e85f500350086767900d201e401c2989000803704ac17a828705220dec20781570a8e008407f879f08a6006c035d22b0441006e04684cd0fa6002426e947500360d1459a40219d9e403c80890010106402a007cecf2006267c8004005850e0a44095839306f6153c2a38001044a365c13a812b2a3e4314082853b000a18ac15c814109b6002c00784291071003e0468275049e133400484dd001e006ea3a8d02801f519411282a902b9002e8078fd31e8e4bf48004009844214ca002c27527ee4f7407f8ecf1fa63d1c7bd900920064004122809502120772001c3191db10006137800900060014000800b001e0b4c00881f110b60114035400f802e0dbc16980110a16216c632400b80060b4c0088001000a002442d8c808003026c00785490522024c00180090016003c2a482910e320b4c008809b0036335c4c080a10042125484480008037143c0018009000a003c2a4853d05220b4c008802b0732))) (q (ReplayFast.packedGroup 6 0xa1c148800300e2001c00080e101fe403c18a80331fa5004e00a8003004e0dd412083a9000a52fc13994370002004c289825d0a1a01f428e81c71932223c10a856c80270a44132827300e20004015803b062a3eec8068985002500ee01d80030b7e004e01d8003004e0ea40028273286e000429e82b301d6170406d93dd0b96465c0248041002501261d4814280770a4401586f9004e001400194bf0dd602fc020800504e6001c148802706ea0a1c132803b0012538201dc00726fa00ec8178fbf1fae17f41be91b2807746d43e4927910d216d4a0c8fe2807312b479b8f7f1f1e18ec78b87bd0e5a4c942824027804e000c0028149050e0a440388007000203845878037a01e0c547e984c324f1009e001800502920a1c148826500e2001c0008037004e07241cc81630072031c18a8f471e2e3f4a01cc29100022b3c26c403784ca00140018273000e000436385710b82014c46540278522000c002814900560a1ca5f826504e601c400380011e720d6401380c70dd63c448b7894b06d24df409d81730062094c3fc91b510ce460c01b82e51eb61ef47f34037895a4f0c79b403196062142013c007004d000e2a88002803b015c00e4027a01e0c547a387bd1fa500760b480b0800700542a58027003a021c1328081000a09cc03880030002067c018822d0376006c01b8bef01fa0fdc8068d6f062a551420e84b9200d00de0dd802500b61e4497885110da601342af4031804e00740438265010200140388003004a000414880310792146c0ac88cb17de143c02d87910d3a1b4c05692810a0602945d2403185220074132800504e601c40018025000200c45f7900d1ade0c5420e82ad200d00c60c9819f000a0094920805b10061a7444780dd09de045c2764027833600760018057000a000c000854b004e01b419b8019289e027404682670f4601cc0168607000a000400182e1004a0a447108253044a0a1c29f840b003a020c51d839b0b0a01ec3fc841f236a291c43584b111e6461432f402d92fe535a013c0010006001400a8275005a006c1148026805b000400a854b13f20014001829104ea009429f83eb0e12260428d850f1d4a13bc276850300c211ec2604003829e000a007d00d1d9e106c801400ba01e40443a7900a8007000c04f8001000606e4057800f01020994043800b0002000c0dc822d003200142088193033e152c0188015006e00b406280d5100607a43cc800d01ed00b6000822d000a269c5ba933d005a11c201bc16502520a62018c19f032608b434c901f0dc63df47de803b130a4064276803108264054aa384b9147e07b468f4031882205ec28880d8805f104c80a402d89de426402a4015800a01ca007c001000606e4057800101d2002c00181b9003210449be827502f6001429f851107d61c2406c88230192003a005c0010006146c0dc40038aa2000a004c3b7055a01ba001c36307520dd4148829302f60004002854b000601c4139808704ca0204005809b24820024002851b033e064c3dc853f0a2200542038ac916de039c365802c802b001407b84ef02e62e948169061082640ea004c09b0011002e0018265010e09cc2a5837505220a1c1498001000a002c09b80c501aa200c2878799002a00c4009c5070365002e149800304e6365c00082250102067c1b1854b0f720ea4148828702f600149ee802f070e004c00580370a7e101c564828f11d100de1f380370dfe00e42098f8103ee40e201ccf7f03ee40aa01bd02f1f16272482d4033a5fa3d1a017c001044a0ea49ee800300e200141e481592bf60056001808104ca021c13983630a961ee41d4837505220a1c14980050a7e00bc27784ed002a087c5b7402f80020894154836306ea0a441498005036601bc0548494802b365c00284ef09da11ec10f849b00ee2e9401b9185036a0054017903b20c23f2482c90651d260eec2fd824300b25182001c54b06c60dd41488287052605ec0008005246a000c00c809b0aba250428d937d00921c2400781670a2205b408082591c5a00c44fe8fa308d238fa001c00113f20d8c2a5858506ea03e41d48291050e0a4c1bd808d000a0894154800300da099c0248e210066031406a879900e6021492c80a70206131c01c8f1901532bec0854039a0523f747c290571ea200e47e240a7800a133427781730e1651d442c8d05175231bc636884906c102163e2800d1cc901ee7bd900f20223f4c8008fbb1e8e00e678b829d1a6211343de4033800600041d4806d0043050c112400fabf6003a001c001044a27e491a83630a961ee41d4837505220a1c149800504ea000c02485f500420c940a08107164a02ca010d3f70e12004eafd800a800709d411292350026096c05d89f90a7e143c8cb802100062604018cb8301ea285a010c4ef09da54641734013a7ba4fdc0098981091213bc27692991749004eafd8a1717050026afd8f7b1fd2283418a400187f209c400040058066004c00280210012054a009c039000a00642a78009004218c40368a03054200c40428119053e112421b81570a8e2dd403d902101e2004c66840858042001431880090a9e0064501806d01fe00c62079001258200c203ac0a9029900c67ff900f20221d4449385b90945002600280190012015c018400985220a1c002806d1406388401880210c6202642a7862f04ce) (q (ReplayFast.packedGroup 6 0x143c3c487910f321bcc134800b099206cc076816080170f2418a85a70446071c2b6847b017100260028009000e0004008800b02a60052005c00d0022002402b8005004a001c0018001050e004c00c81310015004e13a87091912004c84584df02fd00460048007002e000c000800504e6003400880b108fa14e49f281311add00460068005000601c40048057004a00041488287026200da004c00700060004002800d0022007400b85390012006419b851305420a7c00f8b75014203fca6b90012022402c8048a5f25821a2c176900e803f3b44371901d2046406c20a80350d1640541768a5f204100760028001000e00441488293002a0064143801d20023d1c7e9900f20221cb4805401d803a144c04c8293000a00040018007001a00441488015003238841338203050e03fc18685351a4e01a411c81e51f7e40ac41a8fec803b00140008007001a00441498375002a006414380eb05520074005d0011ef63f4c8079011001634c200ec0070526001400080030522005400c8e2104ce5194101828701fe0c341108499092e148c08f8d2700d208e401c8f4b0352074c81640158a720022008c00d000e000c00082730022005412e8d6f003a005c14f851f01fe04645ba401d8dc600bc80f401580220014001827300e200040dd8015062a35bc8068fff1ef6018c28885e1291a40247a3810903a204d200ac001002208b40018273001a001c00b80ff01420054145829501862dd43718f491faa407c9bf8095039d0056000801104ca00140018273286e003400380170a72039400a948d00c6223c00e93ed0a160e2c186801f0266013c1c08c72803f1b8c80f8fbd1efa084480a401d8512000c000847f024a03fa00ac001002206ec28880070a720014139800d0532030c00a8499111e268443b8382802b00040038003039a01e2008c005000652fc1328273001a0004008803f0132097427c802a80230a4c143829100e2000401b829305220034001806506f60234001800d06ea001c00b853928ca0a4c1488071099a16942d38221041e125c2298010801b1524003400984ea0fac3844007800a01cc00680090006000400a80070036054c0988012800f00540068009000600040028291050e0074036800700ae04c428d913b04a63d1c7e98d970016351200ec0070ab2015c098900f29ae40040098f471fa61beca2788090f7a232c1ac8bc8802b000400a82a5002a003400480030002001400e83370032001c2ac8513101203fc8078ecf20024044804927120150076003800504ea0dbc3848c8907d64fdc277815502ae0dc45ba40158012000400a806d04ea0d8c1ba8291001a000c00e80ff27ee003a00ec00100060034002851b0a3a03ac003806d1b2e143c2ac800904ea096412d80a301562bb48e780b707c2126c2938679082e11ec5d2801d2016419483090590e263e2200ac003052200340048001000a00541bd8559101203fc011802729ad005600382910012024a009cecf201a1084800400d80120004006801302a609d400a80b10a36054c09787088027003402b86f90012001c0018001000a0a441438013018e403c7678f471fa6025400f806d003215048008e21019e270c77b8661200e535c25b82e0803f3f4c7a380bd1d9e001c8078057227609d49fb900d200617741dd892500a2285c1d94013800a01cc006805700120004009806d003200a401640138002003400482750026015c0008005025e1c244c0851b09de26fc06f40138012000413a800d000a1bac09794f50e12260479c851b09de13b43b689bf07c2019a006c00500e6001c0898009000602340008005002601b400c801f03760a84006802129ae01a46938ee900621d445a6828d0f62035c8668b5080633b4437184152029008609f82a1037604841ee81150c5a189c0368007000a090403a8299008614f40a5400d8e1e01b40148f110156399403f857509da1a04006401f80260064003806d1c4218b431386f90012000c000800506f60a441438203003e008c010802700d2349c73284ed012e024432d82e70d0e1acc484886f07a63f5c4c1902c804f01b41db40218026001403680010012007c1d480190041008e78c832f02e205d200fc2670c5a189c03684d922de00a410d80ab1cca0c8417384ee802700240038001000a09d4009801f27ee1c244c0804501a613b40118139022a011a00fc00900260dbc00080070226049c0908b74803b012c77040138012000413a800306f6004c9fb8981001e13340af401380120004009851d0115004e000800904ea032c4df8c9904b60a1c00380eb0156028c0098005025e2604277815b0a0d004e64487092216089a004c0270026000c00294370002038400e800500e6000c0138005002600041528273000e03942ac8009007e063c12e85130e4e223c2e4801f09dd00260018027000a004c00082a504e6001c072855901c20994a1b822d03760e2c5a38009007a0a24a46824d00c61e443cc8145111e4da40888e38801300040018027000a004c15280e104e6001c0618009005703fc6b740278026000c13280010056009c00a402b86ee0014a5f943700e2001c02b80b1045a0574386851b07ee26a4196803d02de144414c836d0276022401840278026001400194bf04e650dc00082a5056606ec087825d111e048c27740138026) (ReplayFast.packedGroup 3 0x2807300160024000801b001201b40008003000e002c006801104ea01140028025050e04c4007806b113e0a5a008c3c900e204c418a400b8012000415280090a3a002403680010016000c009800f0a360a4c14380450a1e02e40368489130244ec23d8077002200547ad8f371eae30a47a94015802a106c834808f1f15005681c9035144e3e02008c0111d65004e004800b00da000413a8007000a0702008ced71d76289c76d400b8012000415280010006001c00482650a920014a7e805f00ba0f2403883150ad2146c02094bf286e011403683a906ea03fc88c80bf09f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39625 : (runProg 6 (evenMask 217) (s39625,get4 s39625 0) p39625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h32 h38 h56 h82 h84 h86 h88 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s39625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R (R Z7228 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R (R Z4577 u56 56) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1810,Z5543,Z1810,Z1810⟩,⟨(R u49 Z2610 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3661,Z7434,(R u84 Z175 84)⟩,⟨(R u86 Z1058 86),(R (R Z4817 u38 38) u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1956,(R (R (R Z5758 u38 38) u56 56) u120 120),Z1956,Z1956⟩,⟨(R u127 Z2846 127),(R Z6615 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z3842,(R Z7744 u110 110),Z406⟩,⟨Z1333,(R (R Z4976 u56 56) u120 120),Z1333,Z1333⟩,⟨(R u106 Z2110 106),Z5868,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3092 u44 44),Z6829,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z577,(R Z4132 u87 87),Z577,Z577⟩,⟨(R u32 Z1504 32),Z5153,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6095,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3241 63),(R (R Z7044 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R (R Z7246 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),Z4636,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1834,Z5583,Z1834,Z1834⟩,⟨(R (R Z2672 u20 20) u56 56),Z6404,(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z3701,Z7635,(R u65 Z221 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z4863 u72 72),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z1984,(R (R Z5783 u56 56) u120 120),Z1984,Z1984⟩,⟨(R u113 Z2956 113),Z6668,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R Z7827 u110 110),(R u65 Z452 65)⟩,⟨Z1376,Z5019,Z1376,Z1376⟩,⟨(R u106 Z2182 106),Z5972,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3119,Z6854,Z3119,Z3119⟩⟩,⟨⟨(R u108 Z610 108),Z4176,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u86 Z1544 86),Z5181,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2478,Z6139,Z2478,Z2478⟩,⟨(R u127 Z3261 127),Z7122,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3569,(R (R Z7264 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4710 u56 56) u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1857,Z5628,Z1857,Z1857⟩,⟨(R u49 Z2719 49),Z6490,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3746,Z7667,(R (R Z272 u22 22) u38 38)⟩,⟨Z1273,(R Z4881 u72 72),Z1273,Z1273⟩,⟨Z2022,(R Z5807 u38 38),Z2022,Z2022⟩,⟨Z2998,Z6738,Z2998,Z2998⟩⟩,⟨⟨(R u106 Z492 106),(R Z4000 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u32 Z1407 32),Z5046,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u108 Z2273 108),(R Z6015 u110 110),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3166 127),(R (R Z6901 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4368 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5440 u56 56) u87 87) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),(R (R Z6182 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R (R Z7179 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R (R (R Z7287 u18 18) u82 82) u110 110),(R u65 Z117 65)⟩,⟨(R Z969 u87 87),(R Z4747 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1900,(R Z5676 u38 38),Z1900,Z1900⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6563,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u15 Z318 15),Z3774,Z7698,(R u15 Z318 15)⟩,⟨Z1300,Z4916,Z1300,Z1300⟩,⟨Z2061,(R (R Z5832 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u63 Z3030 63),(R (R Z6762 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4052,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1470 u31 31),Z5109,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2303,Z6056,Z2303,Z2303⟩,⟨Z3212,Z6975,Z3212,Z3212⟩⟩,⟨⟨Z703,Z4476,Z703,Z703⟩,⟨(R u106 Z1756 106),(R Z5504 u87 87),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2544 49),(R (R Z6206 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3366,(R (R (R Z7198 u18 18) u82 82) u110 110),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3439,(R (R Z7232 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z742 79),Z4584,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,Z5550,Z1814,Z1814⟩,⟨(R u113 Z2624 113),Z6267,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z182,Z3668,(R Z7449 u110 110),Z182⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4825 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1963,Z5763,Z1963,Z1963⟩,⟨(R u49 Z2914 49),Z6630,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3848,(R Z7755 u110 110),(R u1 Z415 1)⟩,⟨(R Z1339 u82 82),Z4983,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 Z2116 106),(R (R Z5872 u56 56) u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3097 u44 44),Z6836,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),Z4142,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1512 32),(R Z5159 u38 38),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2401,(R (R Z6104 u18 18) u82 82),Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R (R (R Z7049 u18 18) u82 82) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R (R Z7250 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z760 15),Z4676,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1845,Z5596,Z1845,Z1845⟩,⟨(R u84 Z2683 84),Z6448,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3716,Z7641,(R u65 Z232 65)⟩,⟨Z1235,(R Z4867 u72 72),Z1235,Z1235⟩,⟨Z1999,(R (R Z5787 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2966,(R Z6691 u110 110),Z2966,Z2966⟩⟩,⟨⟨Z462,Z3882,Z7831,Z462⟩,⟨Z1389,(R Z5024 u38 38),Z1389,Z1389⟩,⟨Z2204,Z5987,Z2204,Z2204⟩,⟨(R u63 Z3127 63),Z6866,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4188,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5187 u56 56) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u108 Z2499 108),Z6148,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3267 63),Z7134,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3589,(R (R Z7269 u18 18) u82 82),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4720,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z1861 108),(R (R Z5647 u56 56) u120 120),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2732 113),Z6511,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3758,(R Z7682 u110 110),(R u86 Z283 86)⟩,⟨Z1282,(R Z4892 u72 72),Z1282,Z1282⟩,⟨Z2028,(R (R (R Z5811 u38 38) u56 56) u120 120),Z2028,Z2028⟩,⟨Z3004,(R (R Z6748 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4016 u38 38) u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1423,(R (R Z5051 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6022,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3188,(R (R Z6906 u18 18) u82 82),Z3188,Z3188⟩⟩,⟨⟨Z671,(R (R Z4410 u56 56) u120 120),Z671,Z671⟩,⟨Z1712,(R (R Z5464 u38 38) u87 87),Z1712,Z1712⟩,⟨(R u113 Z2530 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R (R (R Z7184 u18 18) u82 82) u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R (R Z7291 u18 18) u82 82),(R u65 Z128 65)⟩,⟨(R u84 Z1004 84),(R Z4754 u72 72),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1907,Z5693,Z1907,Z1907⟩,⟨(R u86 Z2788 86),Z6578,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3799,(R Z7714 u110 110),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1309 u18 18),Z4920,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5836 u56 56) u120 120),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u127 Z3049 127),Z6784,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4084,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1480,(R (R Z5124 u56 56) u120 120),Z1480,Z1480⟩,⟨Z2339,Z6070,Z2339,Z2339⟩,⟨Z3221,(R Z6988 u110 110),Z3221,Z3221⟩⟩,⟨⟨Z718,Z4494,Z718,Z718⟩,⟨Z1783,Z5511,Z1783,Z1783⟩,⟨(R u113 Z2568 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3376,(R (R Z7215 u18 18) u82 82),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R (R Z7237 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z746 79),(R Z4606 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1819,(R (R (R Z5556 u38 38) u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2635 113),(R Z6280 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3684,(R Z7464 u110 110),Z194⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4837 u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z1972 u110 110),Z5774,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u49 Z2932 49),Z6642,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7773,(R u65 Z434 65)⟩,⟨Z1355,(R Z4993 u38 38),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5956,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3107 108),Z6845,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4154 u38 38),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1525 u22 22),(R Z5163 u38 38),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6120,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z7079,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R (R Z7255 u18 18) u82 82),(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R (R Z4684 u56 56) u120 120),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u108 Z1849 108),(R (R Z5614 u56 56) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u84 Z2693 84),Z6460,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3724,Z7649,(R u65 Z239 65)⟩,⟨Z1260,(R (R Z4872 u38 38) u72 72),Z1260,Z1260⟩,⟨Z2004,(R (R (R Z5793 u38 38) u56 56) u120 120),Z2004,Z2004⟩,⟨(R Z2988 u42 42),Z6713,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),Z3970,Z7842,(R Z482 u42 42)⟩,⟨Z1394,Z5030,Z1394,Z1394⟩,⟨(R u108 Z2223 108),Z5996,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3151 127),(R Z6880 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4332 u87 87),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5191 u56 56) u120 120),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2511 49),Z6164,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7155,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R (R (R Z7274 u18 18) u82 82) u110 110),(R u1 Z92 1)⟩,⟨Z935,(R (R Z4728 u56 56) u120 120),Z935,Z935⟩,⟨Z1867,(R (R Z5651 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2743 113),Z6531,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3762,Z7686,(R u86 Z293 86)⟩,⟨Z1287,(R Z4900 u72 72),Z1287,Z1287⟩,⟨Z2037,(R (R (R Z5815 u38 38) u56 56) u120 120),Z2037,Z2037⟩,⟨(R u106 Z3008 106),(R (R Z6753 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z502,(R Z4032 u72 72),Z502,Z502⟩,⟨(R u84 Z1434 84),(R (R Z5055 u56 56) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6031,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3195,(R (R Z6910 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨Z688,Z4432,Z688,Z688⟩,⟨(R Z1736 u42 42),(R (R (R (R Z5478 u38 38) u56 56) u87 87) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2534 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3342,(R (R Z7189 u18 18) u82 82),Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7346,Z141⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4764 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1918,Z5704,Z1918,Z1918⟩,⟨(R u86 Z2798 86),(R Z6587 u110 110),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z364,Z3811,(R Z7727 u110 110),Z364⟩,⟨Z1317,(R Z4962 u87 87),Z1317,Z1317⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z6814 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4104,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R Z5129 u38 38),Z1494,Z1494⟩,⟨(R Z2344 u110 110),Z6078,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3227 u110 110),Z7021,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4504 u56 56) u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1788,Z5519,Z1788,Z1788⟩,⟨(R u113 Z2573 113),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3394,(R (R Z7219 u18 18) u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R (R Z7241 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z750 79),(R Z4620 u38 38),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1825,(R (R Z5574 u56 56) u120 120),Z1825,Z1825⟩,⟨(R Z2668 u56 56),Z6304,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u1 Z206 1),Z3691,(R Z7593 u110 110),(R u1 Z206 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4845 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z1976 u110 110),Z5779,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u113 Z2947 113),(R Z6659 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,Z7794,(R u65 Z446 65)⟩,⟨(R Z1366 u31 31),(R Z5012 u38 38),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u106 Z2172 106),(R (R Z5963 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u108 Z3113 108),Z6849,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z604 108),Z4168,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u86 Z1534 86),Z5170,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6132,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7114 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R (R Z7259 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4698 u56 56) u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u108 Z1853 108),(R Z5620 u38 38),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2706 49),Z6471,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z258,Z3739,(R Z7656 u110 110),Z258⟩,⟨Z1265,(R Z4877 u72 72),Z1265,Z1265⟩,⟨Z2010,(R Z5803 u38 38),Z2010,Z2010⟩,⟨Z2992,(R Z6727 u110 110),Z2992,Z2992⟩⟩,⟨⟨Z486,(R (R Z3992 u72 72) u87 87),Z486,Z486⟩,⟨(R u32 Z1400 32),Z5034,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6003,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3162 127),Z6889,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4357 u56 56) u87 87) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5423 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7173 u18 18) u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R (R (R Z7279 u18 18) u82 82) u110 110),(R u1 Z104 1)⟩,⟨(R u84 Z951 84),(R Z4738 u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1894 u38 38),(R (R Z5669 u56 56) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2753,Z6548,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3767,Z7690,(R u15 Z309 15)⟩,⟨Z1292,Z4908,Z1292,Z1292⟩,⟨(R Z2052 u38 38),Z5827,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3013,(R (R Z6757 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨Z506,(R (R (R Z4040 u56 56) u72 72) u120 120),Z506,Z506⟩,⟨Z1447,Z5102,Z1447,Z1447⟩,⟨(R u108 Z2293 108),(R (R Z6036 u18 18) u82 82),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3200,(R (R Z6915 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z693,(R (R Z4460 u56 56) u120 120),Z693,Z693⟩,⟨Z1751,(R (R (R Z5496 u56 56) u87 87) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2540 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3353,(R (R Z7193 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3647,(R Z7366 u110 110),(R Z162 u20 20)⟩,⟨Z1037,(R (R (R (R Z4810 u56 56) u72 72) u87 87) u120 120),Z1037,Z1037⟩,⟨Z1923,(R Z5753 u38 38),Z1923,Z1923⟩,⟨(R u63 Z2820 63),Z6600,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3817,Z7733,(R Z376 u24 24)⟩,⟨Z1324,Z4969,Z1324,Z1324⟩,⟨(R Z2104 u42 42),(R (R Z5861 u56 56) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,Z6822,Z3071,Z3071⟩⟩,⟨⟨Z562,(R (R Z4112 u56 56) u120 120),Z562,Z562⟩,⟨Z1499,Z5137,Z1499,Z1499⟩,⟨Z2352,(R Z6087 u110 110),Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4560,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1797,Z5528,Z1797,Z1797⟩,⟨(R u49 Z2595 49),(R (R Z6226 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3413,(R (R Z7224 u18 18) u82 82),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R (R Z7229 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z737 15),(R (R Z4578 u56 56) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1811,Z5546,Z1811,Z1811⟩,⟨(R u113 Z2621 113),(R (R Z6232 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z176,Z3663,Z7443,Z176⟩,⟨(R u86 Z1059 86),(R Z4818 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1957,(R Z5759 u38 38),Z1957,Z1957⟩,⟨(R u127 Z2849 127),Z6623,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3843,Z7747,(R u1 Z408 1)⟩,⟨(R Z1335 u82 82),Z4977,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u106 Z2112 106),(R (R Z5869 u56 56) u120 120),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z3094 u44 44),Z6830,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z579,Z4134,Z579,Z579⟩,⟨Z1506,(R (R Z5154 u56 56) u120 120),Z1506,Z1506⟩,⟨(R Z2371 u42 42),Z6098,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3242 63),(R (R Z7045 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R (R Z7247 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R (R Z4638 u56 56) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1837,(R (R Z5584 u56 56) u120 120),Z1837,Z1837⟩,⟨(R (R Z2673 u20 20) u56 56),Z6412,(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z225 65),Z3703,Z7636,(R u65 Z225 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4864 u72 72),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z1989,Z5784,Z1989,Z1989⟩,⟨(R u113 Z2958 113),Z6670,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z3879,(R Z7828 u110 110),Z455⟩,⟨Z1381,Z5020,Z1381,Z1381⟩,⟨(R (R u106 Z2187 106) u110 110),Z5980,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3124,(R Z6859 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4178 u56 56) u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1545,Z5182,Z1545,Z1545⟩,⟨(R Z2479 u44 44),Z6140,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3263 127),(R Z7124 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R (R Z7265 u18 18) u82 82),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4712 u56 56) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z1858 108),Z5630,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2724,Z6492,Z2724,Z2724⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3747,(R Z7669 u110 110),(R (R Z273 u22 22) u38 38)⟩,⟨Z1274,(R Z4882 u72 72),Z1274,Z1274⟩,⟨Z2024,(R (R (R Z5808 u38 38) u56 56) u120 120),Z2024,Z2024⟩,⟨(R u106 Z3001 106),Z6739,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4002 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1410,Z5047,Z1410,Z1410⟩,⟨(R u108 Z2275 108),(R Z6016 u110 110),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3175,(R (R Z6902 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z4374,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5441 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R (R Z6184 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R (R Z7180 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R (R (R Z7288 u18 18) u82 82) u110 110),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z4748 u56 56) u72 72) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1901,(R (R (R Z5677 u38 38) u56 56) u120 120),Z1901,Z1901⟩,⟨(R (R Z2778 u22 22) u38 38),Z6568,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3793,Z7702,(R u15 Z320 15)⟩,⟨Z1301,Z4917,Z1301,Z1301⟩,⟨Z2067,Z5833,Z2067,Z2067⟩,⟨(R u63 Z3036 63),(R (R Z6763 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4068,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1471 u31 31),Z5111,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2318,Z6059,Z2318,Z2318⟩,⟨Z3214,(R Z6978 u110 110),Z3214,Z3214⟩⟩,⟨⟨Z708,(R Z4478 u38 38),Z708,Z708⟩,⟨Z1761,(R (R (R Z5506 u56 56) u87 87) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2546 49),(R (R Z6207 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R (R Z7199 u18 18) u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R (R (R Z7234 u18 18) u82 82) u110 110),(R u1 Z9 1)⟩,⟨(R u79 Z743 79),(R Z4592 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,(R Z5553 u38 38),Z1815,Z1815⟩,⟨(R u113 Z2632 113),Z6271,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3670,Z7450,(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4828 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1966,Z5764,Z1966,Z1966⟩,⟨(R u49 Z2920 49),Z6632,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3854,Z7758,(R u1 Z423 1)⟩,⟨(R Z1340 u82 82),Z4987,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2119 106),(R (R Z5887 u18 18) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3099,Z6838,Z3099,Z3099⟩⟩,⟨⟨(R Z590 u44 44),Z4144,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1513 32),(R Z5160 u38 38),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6107,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R (R Z7251 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4678,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u108 Z1846 108),(R Z5608 u38 38),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2687,Z6450,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z233 65),Z3719,Z7642,(R u65 Z233 65)⟩,⟨Z1236,(R (R Z4868 u38 38) u72 72),Z1236,Z1236⟩,⟨Z2001,Z5788,Z2001,Z2001⟩,⟨Z2978,(R Z6695 u110 110),Z2978,Z2978⟩⟩,⟨⟨Z465,Z3885,Z7832,Z465⟩,⟨Z1390,(R Z5025 u38 38),Z1390,Z1390⟩,⟨(R Z2212 u44 44),Z5991,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R Z6870 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4316 u87 87),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5188,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2504 u110 110),(R Z6155 u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7142,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3591,(R (R Z7270 u18 18) u82 82),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4722 u56 56) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z1862 108),Z5648,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2733 113),(R Z6518 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3759,(R Z7683 u110 110),(R u86 Z290 86)⟩,⟨Z1283,(R Z4893 u72 72),Z1283,Z1283⟩,⟨Z2029,(R Z5812 u38 38),Z2029,Z2029⟩,⟨(R u106 Z3005 106),(R (R Z6749 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z499,(R Z4020 u72 72),Z499,Z499⟩,⟨Z1424,Z5052,Z1424,Z1424⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6024,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3189,(R (R Z6907 u18 18) u82 82),Z3189,Z3189⟩⟩,⟨⟨Z677,(R (R Z4412 u56 56) u120 120),Z677,Z677⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R (R Z5470 u56 56) u87 87) u120 120),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2531 113),(R (R Z6191 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R (R Z7185 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R (R Z7292 u18 18) u82 82),(R u65 Z129 65)⟩,⟨(R u84 Z1005 84),(R Z4756 u72 72),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1911,Z5698,Z1911,Z1911⟩,⟨(R u86 Z2789 86),Z6579,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨Z354,Z3800,Z7715,Z354⟩,⟨(R Z1310 u18 18),(R Z4952 u87 87),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5837,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u127 Z3051 127),Z6786,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4086 u38 38),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1490,Z5125,Z1490,Z1490⟩,⟨Z2341,Z6071,Z2341,Z2341⟩,⟨(R Z3224 u110 110),Z6989,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z719 u110 110),Z4498,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1785,(R Z5512 u38 38),Z1785,Z1785⟩,⟨(R u113 Z2569 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3378,(R (R Z7216 u18 18) u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R (R Z7238 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R Z4608 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1821,(R Z5558 u38 38),Z1821,Z1821⟩,⟨(R u113 Z2636 113),Z6283,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3686,Z7471,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4839 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z1973,Z5775,Z1973,Z1973⟩,⟨(R u113 Z2940 113),Z6643,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3863,Z7779,(R u65 Z437 65)⟩,⟨Z1356,Z4994,Z1356,Z1356⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5959,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3108,Z6846,Z3108,Z3108⟩⟩,⟨⟨(R u108 Z600 108),(R Z4156 u38 38),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u86 Z1531 86),(R Z5164 u38 38),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6122,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7103 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R (R Z7256 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u15 Z765 15),Z4688,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1850,Z5615,Z1850,Z1850⟩,⟨(R Z2694 u120 120),Z6464,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z244,Z3733,Z7650,Z244⟩,⟨Z1261,(R (R (R (R Z4873 u38 38) u56 56) u72 72) u120 120),Z1261,Z1261⟩,⟨Z2006,(R Z5794 u38 38),Z2006,Z2006⟩,⟨(R Z2989 u42 42),(R (R Z6714 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),(R Z3974 u72 72),(R Z7849 u110 110),(R Z483 u42 42)⟩,⟨(R u32 Z1395 32),Z5031,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u108 Z2224 108),Z5998,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3152 127),Z6881,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4340 u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z5192,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u49 Z2512 49),Z6168,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3291 127),(R Z7159 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3603,(R (R Z7275 u18 18) u82 82),(R u1 Z100 1)⟩,⟨Z936,Z4732,Z936,Z936⟩,⟨Z1871,(R Z5663 u38 38),Z1871,Z1871⟩,⟨(R u113 Z2744 113),Z6535,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3763,Z7687,(R Z295 u72 72)⟩,⟨Z1288,(R (R (R Z4901 u56 56) u72 72) u120 120),Z1288,Z1288⟩,⟨Z2039,Z5824,Z2039,Z2039⟩,⟨Z3009,(R (R Z6754 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u106 Z503 106),(R Z4034 u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u84 Z1435 84),(R Z5088 u87 87),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2285 108),Z6032,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3196,(R (R Z6911 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨Z689,Z4448,Z689,Z689⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5479 u38 38) u87 87),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2536 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3345,(R (R Z7190 u18 18) u82 82),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z146,Z3642,Z7352,Z146⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z4765 u56 56) u72 72) u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1919,(R (R Z5705 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u86 Z2799 86),(R Z6588 u110 110),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z366,Z3813,(R Z7729 u110 110),Z366⟩,⟨Z1318,(R (R (R Z4963 u56 56) u87 87) u120 120),Z1318,Z1318⟩,⟨Z2095,Z5856,Z2095,Z2095⟩,⟨(R u127 Z3062 127),Z6818,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4106,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,Z5134,Z1495,Z1495⟩,⟨(R Z2345 u110 110),Z6079,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3228 u110 110),(R Z7031 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R Z723 u110 110),Z4508,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1789,Z5520,Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R (R Z7220 u18 18) u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R (R Z7242 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4628,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1828,Z5577,Z1828,Z1828⟩,⟨(R (R Z2669 u20 20) u56 56),Z6307,(R (R Z2669 u20 20) u56 56),(R (R Z2669 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z211 1),Z3692,Z7596,(R u1 Z211 1)⟩,⟨Z1141,(R Z4848 u72 72),Z1141,Z1141⟩,⟨Z1977,(R (R Z5780 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z6662,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,Z7802,(R u65 Z447 65)⟩,⟨Z1369,Z5013,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5964 u18 18) u82 82),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3114 108),Z6850,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z606 108),Z4170,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u86 Z1535 86),Z5178,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2454,Z6134,Z2454,Z2454⟩,⟨(R u127 Z3258 127),Z7119,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R (R (R Z7261 u18 18) u82 82) u110 110),(R u1 Z44 1)⟩,⟨(R u79 Z785 79),(R (R Z4700 u56 56) u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1854,(R Z5621 u38 38),Z1854,Z1854⟩,⟨(R u49 Z2707 49),Z6472,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3741,Z7657,(R Z269 u38 38)⟩,⟨Z1267,(R Z4878 u72 72),Z1267,Z1267⟩,⟨Z2013,(R (R (R Z5804 u38 38) u56 56) u120 120),Z2013,Z2013⟩,⟨(R u106 Z2994 106),(R (R Z6731 u18 18) u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z488,(R Z3994 u72 72),Z488,Z488⟩,⟨(R u32 Z1401 32),Z5035,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6004,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3163 127),Z6891,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4358 u56 56) u87 87) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5427 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2520 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3317,(R (R Z7176 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z113,Z3615,(R (R Z7280 u18 18) u82 82),Z113⟩,⟨(R u84 Z952 84),(R Z4741 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1896 u38 38),Z5670,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6555 u110 110),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u15 Z314 15),Z3769,Z7691,(R u15 Z314 15)⟩,⟨Z1294,Z4909,Z1294,Z1294⟩,⟨(R (R Z2053 u38 38) u56 56),Z5828,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3018,(R (R Z6758 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z512,(R Z4042 u72 72),Z512,Z512⟩,⟨Z1452,Z5103,Z1452,Z1452⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨Z3201,(R (R Z6916 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z694,Z4462,Z694,Z694⟩,⟨(R u106 Z1752 106),(R Z5499 u87 87),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2541,(R (R Z6202 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3355,(R (R Z7194 u18 18) u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z163,Z3649,Z7368,Z163⟩,⟨(R Z1046 u22 22),(R (R Z4811 u72 72) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1951,(R Z5755 u38 38),Z1951,Z1951⟩,⟨(R u63 Z2824 63),Z6604,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3820,Z7734,(R Z377 u24 24)⟩,⟨Z1326,(R Z4970 u38 38),Z1326,Z1326⟩,⟨(R Z2105 u42 42),(R (R Z5863 u56 56) u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3073,(R Z6825 u110 110),Z3073,Z3073⟩⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,⟨Z1500,(R Z5148 u38 38),Z1500,Z1500⟩,⟨Z2358,Z6090,Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R (R Z7041 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4568,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1798,(R (R Z5529 u56 56) u120 120),Z1798,Z1798⟩,⟨(R u49 Z2597 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3415,(R (R Z7225 u18 18) u82 82),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R (R Z7230 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z739 15),(R (R Z4579 u56 56) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1812,Z5547,Z1812,Z1812⟩,⟨(R u113 Z2622 113),Z6248,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3665,Z7444,(R u84 Z177 84)⟩,⟨(R Z1075 u87 87),(R Z4822 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1960,(R Z5760 u38 38),Z1960,Z1960⟩,⟨(R (R Z2855 u87 87) u120 120),Z6624,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3845,(R Z7750 u110 110),(R u1 Z411 1)⟩,⟨(R Z1336 u82 82),Z4981,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u106 Z2113 106),(R (R Z5870 u56 56) u120 120),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3095 u44 44),Z6832,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),Z4136,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1507,Z5155,Z1507,Z1507⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6102 u18 18) u82 82),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7046 u18 18) u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R (R Z7248 u18 18) u82 82),(R u65 Z29 65)⟩,⟨Z758,(R (R Z4640 u56 56) u120 120),Z758,Z758⟩,⟨(R Z1840 u44 44),(R (R Z5585 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2681,Z6420,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z226 65),Z3704,(R Z7639 u110 110),(R u65 Z226 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z4865 u56 56) u72 72) u120 120),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z1990,Z5785,Z1990,Z1990⟩,⟨Z2961,Z6672,Z2961,Z2961⟩⟩,⟨⟨Z459,Z3880,(R Z7829 u110 110),Z459⟩,⟨Z1382,(R Z5021 u38 38),Z1382,Z1382⟩,⟨Z2189,Z5984,Z2189,Z2189⟩,⟨(R u63 Z3125 63),Z6863,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z612,(R (R Z4180 u56 56) u120 120),Z612,Z612⟩,⟨(R u86 Z1546 86),(R (R Z5184 u56 56) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u108 Z2497 108),Z6144,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3264,Z7125,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R (R Z7266 u18 18) u82 82),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4714,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z1859 108),Z5638,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2727 113),Z6495,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3749,Z7670,(R u86 Z281 86)⟩,⟨Z1277,(R Z4889 u72 72),Z1277,Z1277⟩,⟨Z2025,(R Z5809 u38 38),Z2025,Z2025⟩,⟨Z3002,(R Z6744 u110 110),Z3002,Z3002⟩⟩,⟨⟨Z496,(R Z4004 u72 72),Z496,Z496⟩,⟨(R u32 Z1413 32),(R (R Z5048 u56 56) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u108 Z2276 108),Z6018,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3177,(R (R Z6904 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4400,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5450 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R (R Z7181 u18 18) u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R (R (R Z7289 u18 18) u82 82) u110 110),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4749 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1905,(R Z5679 u38 38),Z1905,Z1905⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6572,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u79 Z341 79),Z3794,Z7705,(R u79 Z341 79)⟩,⟨Z1304,(R (R Z4918 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2077 u120 120),Z5834,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 Z3037 63),Z6768,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4070,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1478,(R (R Z5112 u56 56) u120 120),Z1478,Z1478⟩,⟨Z2319,Z6066,Z2319,Z2319⟩,⟨Z3216,Z6982,Z3216,Z3216⟩⟩,⟨⟨Z709,Z4482,Z709,Z709⟩,⟨Z1765,(R (R (R Z5507 u56 56) u87 87) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2547 49),(R (R Z6208 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3373,(R (R Z7200 u18 18) u82 82),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R (R Z7235 u18 18) u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z744 79),(R Z4600 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z5554 u38 38),Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6272,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3680,Z7452,(R u84 Z187 84)⟩,⟨(R u86 Z1110 86),(R (R (R Z4835 u56 56) u72 72) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1969,(R (R Z5765 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u49 Z2921 49),(R Z6638 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3858,Z7766,(R u1 Z424 1)⟩,⟨Z1341,(R (R Z4988 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2135,Z5954,Z2135,Z2135⟩,⟨(R u108 Z3100 108),Z6839,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4149,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1516 32),(R Z5161 u38 38),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6112,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R (R (R Z7253 u18 18) u82 82) u110 110),(R u65 Z34 65)⟩,⟨(R u15 Z762 15),Z4680,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1847,Z5609,Z1847,Z1847⟩,⟨(R u84 Z2688 84),Z6456,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3721,Z7643,(R u65 Z237 65)⟩,⟨Z1256,(R (R Z4870 u38 38) u72 72),Z1256,Z1256⟩,⟨Z2002,(R Z5791 u38 38),Z2002,Z2002⟩,⟨Z2980,(R Z6700 u110 110),Z2980,Z2980⟩⟩,⟨⟨Z471,Z3886,(R Z7838 u110 110),Z471⟩,⟨Z1392,(R (R (R Z5026 u38 38) u56 56) u120 120),Z1392,Z1392⟩,⟨(R Z2214 u44 44),Z5992,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3138 63),Z6872,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4320 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z5189,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u49 Z2509 49),Z6159,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z7149,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R (R Z7271 u18 18) u82 82),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4724 u56 56) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1863,Z5649,Z1863,Z1863⟩,⟨(R u113 Z2738 113),Z6522,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z291,Z3760,(R Z7684 u110 110),Z291⟩,⟨Z1285,(R Z4894 u72 72),Z1285,Z1285⟩,⟨Z2030,(R Z5813 u38 38),Z2030,Z2030⟩,⟨Z3006,(R (R Z6751 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u106 Z500 106),(R Z4028 u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u84 Z1428 84),Z5053,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6028,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3193,(R (R Z6908 u18 18) u82 82),Z3193,Z3193⟩⟩,⟨⟨Z682,Z4418,Z682,Z682⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5471 u87 87),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2532 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R (R Z7186 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,Z7332,(R u65 Z130 65)⟩,⟨(R u84 Z1006 84),(R Z4758 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1912,(R (R Z5699 u56 56) u120 120),Z1912,Z1912⟩,⟨Z2796,Z6580,Z2796,Z2796⟩⟩,⟨⟨Z357,Z3808,Z7716,Z357⟩,⟨(R Z1314 u18 18),(R Z4953 u87 87),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5853,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3056 127),(R Z6789 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4088 u38 38),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1491,Z5126,Z1491,Z1491⟩,⟨(R Z2342 u110 110),Z6074,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3225,(R Z7018 u110 110),Z3225,Z3225⟩⟩,⟨⟨(R Z720 u110 110),Z4500,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1786,Z5517,Z1786,Z1786⟩,⟨(R u113 Z2570 113),(R (R (R Z6218 u18 18) u82 82) u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3380,(R (R Z7217 u18 18) u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R (R Z7239 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R (R (R Z4610 u38 38) u56 56) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1822,Z5562,Z1822,Z1822⟩,⟨Z2645,Z6287,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3689,Z7473,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4840 u38 38) u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z1974 u110 110),(R (R Z5776 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u113 Z2943 113),Z6648,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3864,Z7785,(R u65 Z440 65)⟩,⟨Z1361,(R (R Z4999 u56 56) u120 120),Z1361,Z1361⟩,⟨(R u106 Z2170 106),Z5960,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u108 Z3109 108),Z6847,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z601 108),Z4158,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1532,Z5167,Z1532,Z1532⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6124,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z7107,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,(R (R Z7257 u18 18) u82 82),(R u1 Z39 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4692,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1851,(R Z5617 u38 38),Z1851,Z1851⟩,⟨Z2700,Z6468,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3735,Z7651,Z247⟩,⟨Z1262,(R (R Z4874 u38 38) u72 72),Z1262,Z1262⟩,⟨Z2007,(R Z5795 u38 38),Z2007,Z2007⟩,⟨(R Z2990 u42 42),Z6720,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),(R Z3978 u72 72),(R Z7850 u110 110),(R Z484 u42 42)⟩,⟨Z1397,Z5032,Z1397,Z1397⟩,⟨Z2235,Z6000,Z2235,Z2235⟩,⟨(R u127 Z3153 127),Z6882,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4352 u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z5419 u87 87),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u49 Z2514 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R Z7167 u110 110),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3604,(R (R Z7276 u18 18) u82 82),(R u1 Z101 1)⟩,⟨(R Z941 u20 20),(R Z4733 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1892 u38 38),Z5667,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2745 113),Z6539,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3764,Z7688,Z300⟩,⟨Z1289,(R (R (R Z4902 u56 56) u72 72) u120 120),Z1289,Z1289⟩,⟨Z2048,(R (R Z5825 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u106 Z3010 106),(R (R Z6755 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4036 u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u84 Z1440 84),(R (R (R Z5099 u56 56) u87 87) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2287 108),(R (R Z6034 u18 18) u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3197,(R (R (R Z6913 u18 18) u82 82) u110 110),Z3197,Z3197⟩⟩,⟨⟨Z690,Z4456,Z690,Z690⟩,⟨(R u106 Z1749 106),(R (R (R Z5485 u56 56) u87 87) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2537 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R (R Z7191 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z156,Z3644,Z7353,Z156⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4767 u72 72),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1920,(R (R Z5706 u56 56) u120 120),Z1920,Z1920⟩,⟨(R Z2800 u120 120),Z6591,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z374 u24 24),Z3814,Z7730,(R Z374 u24 24)⟩,⟨Z1320,(R Z4964 u87 87),Z1320,Z1320⟩,⟨Z2096,(R (R Z5857 u56 56) u120 120),Z2096,Z2096⟩,⟨(R u127 Z3063 127),Z6819,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4108,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R (R Z5135 u56 56) u120 120),Z1496,Z1496⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨(R Z3229 u110 110),(R (R Z7037 u18 18) u82 82),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u15 Z727 15),Z4512,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1791,Z5522,Z1791,Z1791⟩,⟨(R Z2593 u82 82),(R (R Z6223 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3397,(R (R Z7221 u18 18) u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R (R (R Z7244 u18 18) u82 82) u110 110),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z4632,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1830,(R (R Z5578 u56 56) u120 120),Z1830,Z1830⟩,⟨(R (R Z2670 u20 20) u56 56),Z6328,(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z213 1),Z3697,Z7633,(R u1 Z213 1)⟩,⟨Z1142,(R (R Z4859 u38 38) u72 72),Z1142,Z1142⟩,⟨Z1978,Z5781,Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z6663,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3874,Z7820,(R u65 Z449 65)⟩,⟨Z1370,Z5016,Z1370,Z1370⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5967,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6852 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4172,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1536,Z5179,Z1536,Z1536⟩,⟨Z2469,Z6135,Z2469,Z2469⟩,⟨(R u127 Z3259 127),Z7120,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R (R Z7262 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),Z4704,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 Z1855 108),(R (R (R Z5622 u38 38) u56 56) u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2712 49),Z6482,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3742,Z7659,(R (R Z270 u22 22) u38 38)⟩,⟨Z1268,(R Z4879 u72 72),Z1268,Z1268⟩,⟨Z2015,(R Z5805 u38 38),Z2015,Z2015⟩,⟨Z2995,Z6736,Z2995,Z2995⟩⟩,⟨⟨(R u106 Z489 106),(R Z3996 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1404,Z5042,Z1404,Z1404⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6007,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3164 127),Z6894,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4359 u56 56) u87 87) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5428 u56 56) u87 87) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R Z6175 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R (R Z7177 u18 18) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R Z7281 u18 18) u82 82),(R u65 Z115 65)⟩,⟨(R u84 Z953 84),(R (R Z4742 u38 38) u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1897,Z5671,Z1897,Z1897⟩,⟨(R (R Z2775 u22 22) u56 56),(R Z6556 u110 110),(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨(R u15 Z315 15),Z3771,(R Z7693 u110 110),(R u15 Z315 15)⟩,⟨Z1295,Z4911,Z1295,Z1295⟩,⟨Z2057,(R (R Z5829 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u63 Z3024 63),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4044 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,Z5105,Z1464,Z1464⟩,⟨Z2300,Z6043,Z2300,Z2300⟩,⟨Z3208,Z6971,Z3208,Z3208⟩⟩,⟨⟨Z695,Z4464,Z695,Z695⟩,⟨(R u106 Z1753 106),(R (R (R Z5500 u56 56) u87 87) u120 120),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2542 49),(R (R Z6203 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R (R Z7195 u18 18) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3651,Z7382,(R Z164 u20 20)⟩,⟨(R Z1048 u22 22),(R Z4813 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1953,(R Z5756 u38 38),Z1953,Z1953⟩,⟨(R u63 Z2826 63),Z6607,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3823,Z7738,(R Z378 u24 24)⟩,⟨Z1327,Z4971,Z1327,Z1327⟩,⟨(R Z2107 u42 42),Z5864,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3082,Z6826,Z3082,Z3082⟩⟩,⟨⟨Z567,Z4116,Z567,Z567⟩,⟨(R u32 Z1501 32),Z5151,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2364,Z6091,Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R (R Z7042 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4572,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z5531,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R (R Z6228 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R (R Z7226 u18 18) u82 82),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,(R (R Z7231 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R (R u15 Z741 15) u31 31),(R (R Z4580 u56 56) u120 120),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1813,(R (R Z5548 u56 56) u120 120),Z1813,Z1813⟩,⟨(R u113 Z2623 113),Z6264,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3666,Z7446,(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z4823 u56 56) u72 72) u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z1962,Z5762,Z1962,Z1962⟩,⟨Z2912,Z6628,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),Z3847,Z7751,(R u1 Z414 1)⟩,⟨(R Z1338 u82 82),(R Z4982 u38 38),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2115 106),Z5871,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3096 u44 44),(R Z6835 u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),Z4140,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1510,Z5156,Z1510,Z1510⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6103 u18 18) u82 82),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R (R Z7249 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),Z4648,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1843 u44 44),(R Z5589 u38 38),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u84 Z2682 84),Z6426,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3706,Z7640,(R u65 Z227 65)⟩,⟨(R Z1155 u31 31),(R Z4866 u72 72),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1996,(R (R Z5786 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2965,(R Z6690 u110 110),Z2965,Z2965⟩⟩,⟨⟨Z460,Z3881,Z7830,Z460⟩,⟨Z1388,(R Z5023 u38 38),Z1388,Z1388⟩,⟨Z2203,Z5986,Z2203,Z2203⟩,⟨(R u63 Z3126 63),(R Z6865 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨(R Z1549 u96 96),Z5186,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u108 Z2498 108),Z6147,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3265 63),Z7128,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R (R (R Z7268 u18 18) u82 82) u110 110),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4716,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1860,(R (R Z5640 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2731 113),Z6499,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z282,Z3756,Z7672,Z282⟩,⟨Z1280,(R (R (R Z4891 u56 56) u72 72) u120 120),Z1280,Z1280⟩,⟨Z2027,(R Z5810 u38 38),Z2027,Z2027⟩,⟨(R u106 Z3003 106),Z6745,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z497,(R Z4012 u72 72),Z497,Z497⟩,⟨(R u84 Z1422 84),Z5050,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6019,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3182,(R (R Z6905 u18 18) u82 82),Z3182,Z3182⟩⟩,⟨⟨Z669,Z4404,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5451 u56 56) u87 87) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R Z7182 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R (R Z7290 u18 18) u82 82),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4750 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1906,(R (R Z5684 u56 56) u120 120),Z1906,Z1906⟩,⟨Z2787,Z6576,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z344 79),Z3795,Z7712,(R u79 Z344 79)⟩,⟨Z1307,Z4919,Z1307,Z1307⟩,⟨(R Z2078 u72 72),(R (R Z5835 u56 56) u120 120),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u127 Z3045 127),Z6783,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4072,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,Z5114,Z1479,Z1479⟩,⟨Z2338,Z6067,Z2338,Z2338⟩,⟨Z3218,Z6985,Z3218,Z3218⟩⟩,⟨⟨Z714,Z4492,Z714,Z714⟩,⟨Z1770,Z5509,Z1770,Z1770⟩,⟨(R u49 Z2549 49),(R (R Z6210 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R (R Z7201 u18 18) u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,(R (R Z7236 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),(R Z4604 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,(R Z5555 u38 38),Z1818,Z1818⟩,⟨(R u113 Z2634 113),(R Z6279 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3683,Z7458,(R Z189 u72 72)⟩,⟨(R u86 Z1111 86),(R Z4836 u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z1971 u110 110),Z5767,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u49 Z2930 49),(R Z6640 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3860,Z7767,(R u1 Z426 1)⟩,⟨Z1343,Z4989,Z1343,Z1343⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5955,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3105 108),Z6841,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z593,Z4152,Z593,Z593⟩,⟨Z1519,(R (R (R Z5162 u38 38) u56 56) u120 120),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6119,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z35,Z3539,(R (R Z7254 u18 18) u82 82),Z35⟩,⟨(R u15 Z763 15),(R (R Z4682 u56 56) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1848,Z5613,Z1848,Z1848⟩,⟨(R u84 Z2689 84),Z6458,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3722,Z7645,(R u65 Z238 65)⟩,⟨Z1259,(R (R Z4871 u38 38) u72 72),Z1259,Z1259⟩,⟨Z2003,(R Z5792 u38 38),Z2003,Z2003⟩,⟨(R Z2986 u42 42),Z6703,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z3963 u56 56) u120 120),Z7840,(R Z481 u42 42)⟩,⟨Z1393,(R Z5027 u38 38),Z1393,Z1393⟩,⟨(R u108 Z2217 108),Z5994,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3140 63),(R Z6879 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4324 u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R Z5190 u56 56) u120 120),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u49 Z2510 49),Z6163,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7154 u110 110),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R (R Z7272 u18 18) u82 82),(R u1 Z91 1)⟩,⟨Z917,(R (R Z4726 u56 56) u120 120),Z917,Z917⟩,⟨(R u108 Z1864 108),(R (R Z5650 u56 56) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2739 113),Z6530,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3761,Z7685,(R u86 Z292 86)⟩,⟨Z1286,(R (R (R Z4898 u56 56) u72 72) u120 120),Z1286,Z1286⟩,⟨Z2035,(R (R (R Z5814 u38 38) u56 56) u120 120),Z2035,Z2035⟩,⟨(R u106 Z3007 106),(R (R Z6752 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4030 u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u84 Z1429 84),(R (R Z5054 u56 56) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6030,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3194,(R (R Z6909 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z686,Z4422,Z686,Z686⟩,⟨(R Z1735 u38 38),(R (R Z5475 u38 38) u87 87),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2533 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,(R (R Z7187 u18 18) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z139,Z3639,Z7343,Z139⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4759 u38 38) u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1913,(R (R Z5702 u56 56) u120 120),Z1913,Z1913⟩,⟨(R u86 Z2797 86),(R Z6586 u110 110),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z360,Z3810,Z7717,Z360⟩,⟨Z1315,(R Z4956 u87 87),Z1315,Z1315⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5854 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u127 Z3057 127),Z6790,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4092,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,Z5128,Z1492,Z1492⟩,⟨(R Z2343 u110 110),Z6076,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R Z3226 u110 110),Z7019,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4502 u56 56) u120 120),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1787,(R (R Z5518 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2572 113),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R (R Z7218 u18 18) u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R (R Z7240 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z749 79),(R Z4616 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1824,(R (R Z5563 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2647,Z6292,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3690,Z7578,(R u1 Z201 1)⟩,⟨(R u86 Z1122 86),(R Z4843 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z1975 u110 110),Z5778,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2946 113),Z6652,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R Z7791 u110 110),(R u65 Z441 65)⟩,⟨(R Z1364 u31 31),Z5001,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u106 Z2171 106),(R (R Z5962 u18 18) u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u108 Z3111 108),Z6848,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z602,Z4160,Z602,Z602⟩,⟨Z1533,(R (R Z5169 u56 56) u120 120),Z1533,Z1533⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6128,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z7111,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,(R (R Z7258 u18 18) u82 82),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),Z4696,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z1852 108),(R Z5619 u38 38),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2701 49),Z6470,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z249,Z3737,Z7653,Z249⟩,⟨Z1264,(R (R Z4875 u38 38) u72 72),Z1264,Z1264⟩,⟨Z2009,(R Z5802 u38 38),Z2009,Z2009⟩,⟨(R Z2991 u42 42),Z6724,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),(R Z3980 u72 72),Z7852,(R Z485 u42 42)⟩,⟨Z1398,(R (R Z5033 u56 56) u120 120),Z1398,Z1398⟩,⟨Z2241,Z6002,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R (R Z6884 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4356 u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,(R Z5421 u87 87),Z1659,Z1659⟩,⟨(R u49 Z2515 49),(R (R Z6171 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),(R Z7168 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,(R (R Z7277 u18 18) u82 82),(R u1 Z102 1)⟩,⟨Z943,(R Z4737 u72 72),Z943,Z943⟩,⟨(R Z1893 u38 38),Z5668,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2750,Z6547,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z308 15),Z3765,Z7689,(R u15 Z308 15)⟩,⟨Z1291,Z4907,Z1291,Z1291⟩,⟨(R (R Z2051 u38 38) u56 56),Z5826,(R (R Z2051 u38 38) u56 56),(R (R Z2051 u38 38) u56 56)⟩,⟨(R u106 Z3011 106),(R (R Z6756 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4038 u56 56) u72 72) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1443 u96 96),(R Z5100 u87 87),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u108 Z2288 108),(R (R Z6035 u18 18) u82 82),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3199,(R (R Z6914 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨Z691,(R (R Z4458 u56 56) u120 120),Z691,Z691⟩,⟨Z1750,(R Z5486 u87 87),Z1750,Z1750⟩,⟨(R u113 Z2538 113),(R (R Z6199 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,(R (R Z7192 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z159,Z3645,Z7363,Z159⟩,⟨Z1023,(R (R Z4809 u72 72) u87 87),Z1023,Z1023⟩,⟨Z1922,Z5707,Z1922,Z1922⟩,⟨Z2806,Z6595,Z2806,Z2806⟩⟩,⟨⟨Z375,Z3816,Z7731,Z375⟩,⟨Z1321,Z4966,Z1321,Z1321⟩,⟨Z2099,(R (R Z5860 u56 56) u120 120),Z2099,Z2099⟩,⟨Z3068,Z6820,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4110 u56 56) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,Z5136,Z1497,Z1497⟩,⟨Z2351,(R Z6086 u110 110),Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R (R Z7038 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4556 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1796,(R Z5523 u38 38),Z1796,Z1796⟩,⟨Z2594,(R (R Z6224 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3412,(R (R (R Z7223 u18 18) u82 82) u110 110),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R (R Z7245 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),Z4634,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1831,(R (R Z5581 u56 56) u120 120),Z1831,Z1831⟩,⟨(R Z2671 u20 20),Z6343,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z218,Z3699,Z7634,Z218⟩,⟨Z1148,(R Z4862 u72 72),Z1148,Z1148⟩,⟨Z1983,Z5782,Z1983,Z1983⟩,⟨(R u113 Z2955 113),Z6667,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3875,Z7822,(R u65 Z450 65)⟩,⟨Z1371,(R (R Z5018 u56 56) u120 120),Z1371,Z1371⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5970,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3117 108),Z6853,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z609 108),Z4174,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u86 Z1543 86),(R (R Z5180 u56 56) u120 120),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R Z2477 u44 44),Z6136,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3260 127),Z7121,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,(R (R Z7263 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),Z4708,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1856,(R Z5623 u38 38),Z1856,Z1856⟩,⟨(R u49 Z2717 49),Z6488,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3745,Z7660,(R (R Z271 u22 22) u38 38)⟩,⟨Z1271,(R (R (R Z4880 u56 56) u72 72) u120 120),Z1271,Z1271⟩,⟨Z2016,(R Z5806 u38 38),Z2016,Z2016⟩,⟨(R u106 Z2997 106),Z6737,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z491,(R Z3998 u72 72),Z491,Z491⟩,⟨(R u32 Z1406 32),(R (R Z5044 u56 56) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6008,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3165 127),Z6898,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4364 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5430 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),(R (R Z6176 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,(R (R Z7178 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R (R Z7282 u18 18) u82 82),(R u65 Z116 65)⟩,⟨Z963,(R Z4745 u72 72),Z963,Z963⟩,⟨Z1899,(R Z5674 u38 38),Z1899,Z1899⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6559,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u15 Z317 15),Z3773,Z7694,(R u15 Z317 15)⟩,⟨Z1298,Z4913,Z1298,Z1298⟩,⟨Z2058,Z5831,Z2058,Z2058⟩,⟨(R u63 Z3025 63),(R (R Z6761 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4048 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,(R Z5106 u38 38),Z1465,Z1465⟩,⟨Z2302,Z6050,Z2302,Z2302⟩,⟨Z3210,Z6972,Z3210,Z3210⟩⟩,⟨⟨Z702,Z4468,Z702,Z702⟩,⟨(R u106 Z1755 106),(R (R (R Z5503 u56 56) u87 87) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2543 49),(R (R Z6204 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R (R Z7196 u18 18) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3654,Z7423,(R Z165 u20 20)⟩,⟨(R u86 Z1057 86),(R Z4816 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1954,(R Z5757 u38 38),Z1954,Z1954⟩,⟨(R Z2829 u56 56),Z6608,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z379 u24 24),Z3830,Z7739,(R Z379 u24 24)⟩,⟨Z1330,Z4975,Z1330,Z1330⟩,⟨(R Z2108 u42 42),(R (R Z5867 u56 56) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,Z6828,Z3086,Z3086⟩⟩,⟨⟨Z568,Z4120,Z568,Z568⟩,⟨(R u32 Z1503 32),Z5152,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6094,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3239 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4576,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1809,(R Z5542 u38 38),Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,(R (R Z7227 u18 18) u82 82),Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39625 ok39625)
