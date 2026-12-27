import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s25633 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 61026049810471) (lf 1117024657037197352) (lf 61026049810471) (lf 61026049810471)) (node (lf 5570600981) (lf 882796792805621798) (lf 5570600981) (lf 5570600981)) (node (lf 113643749955258445950943288) (lf 882786895388966932) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13624369291) (lf 1080973869248479299) (lf 13624369291) (lf 13624369291)) (node (lf 65424633258023) (lf 7084387493895012302902) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492374438441861148) (lf 12818677820) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023647) (lf 1098986069003108394) (lf 2023647) (lf 2023647))) (node (node (lf 1237139) (lf 8855337954478412857360) (lf 1237139) (lf 1237139)) (node (lf 1564859) (lf 9298239982621621616704) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 1098953083653816328) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 891820485607211076) (lf 3211559) (lf 3211559))) (node (node (lf 778255) (lf 9150548916650155622428) (lf 778255) (lf 778255)) (node (lf 15638012041) (lf 122605478772748) (lf 15638012041) (lf 15638012041)) (node (lf 7986896979) (lf 1098959680723648524) (lf 7986896979) (lf 7986896979)) (lf 3195211))) (node (node (node (lf 873778601320824964) (lf 85764591607836) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 63225610018867) (lf 9150485876150976970798) (lf 63225610018867) (lf 63225610018867)) (node (lf 47834326425623) (lf 108864469516330) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 891794097328144404) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 702640709391581200) (lf 11745222795) (lf 11745222795)) (node (lf 31339772813353) (lf 9150593966940080570422) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 107764958199876) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 882803390747803698) (lf 17249050873) (lf 17249050873))) (node (node (lf 828750302433935496) (lf 1008892084880736284) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 565315) (lf 9150593976835685220424) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 9002758780282980319240) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 9003002015344788996178) (lf 3457327) (lf 3457327))) (node (node (lf 8191210140627507527822) (lf 864790088797028392) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810629) (lf 122609640030220) (lf 1810629) (lf 1810629)) (node (lf 2007157) (lf 134148203708428) (lf 2007157) (lf 2007157)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 1008913530592428078) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177462849682) (lf 9297996781644673400884) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 991329) (lf 891817741525762098) (lf 991329) (lf 991329)) (node (lf 70926889558077) (lf 6789203551122010554406) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3422724115) (lf 981863889644093456) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184565) (lf 9150548933142830039098) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925351) (lf 990902975072010314) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 8560172056890246201400) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 7084369465202851627036) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 9298276025712291807322) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639371844329750628) (lf 9002839845076273135624) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3326265)) (node (node (lf 352291) (lf 900822184887795752) (lf 352291) (lf 352291)) (node (lf 1974479) (lf 1004400583371014164) (lf 1974479) (lf 1974479)) (node (lf 1135043461982863588) (lf 6567788569145960087572) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3342691))) (node (node (node (lf 9740061023700435124228) (lf 981891934036115520) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11363716799950966136852) (lf 8855364995867386429492) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9224371956933029675210) (lf 1044940129259290680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 9002902911963730853926) (lf 1056863) (lf 1056863))) (node (node (lf 1220629) (lf 7084369458605781860368) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 8855365002464456196160) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 127556167499880) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 1098986069003108412) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280076) (lf 7600923335263932383260) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4899528713) (lf 882780300131205128) (lf 4899528713) (lf 4899528713)) (node (lf 62129856946281) (lf 8560181037701221892104) (lf 62129856946281) (lf 62129856946281)) (lf 3547567)) (node (node (lf 126456052375686) (lf 1117002666804314152) (lf 126456052375686) (lf 126456052375686)) (node (lf 63227757748243) (lf 1004418175557320724) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130775) (lf 6789203541226405904404) (lf 16712130775) (lf 16712130775)) (lf 3482023)))) (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 16040452263) (lf 8264952088618760306734) (lf 16040452263) (lf 16040452263)) (node (lf 761877) (lf 1044940128051331110) (lf 761877) (lf 761877)) (node (lf 141303956283625) (lf 990873288056471572) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1206973497100812292) (lf 1008919579315667022) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 101717107957911) (lf 7379562420672666271798) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 891820491177246788) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 1098999263142838314) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159251) (lf 9150548910053085855760) (lf 12282159251) (lf 12282159251)) (node (lf 35738222010401) (lf 8855365006862502707272) (lf 35738222010401) (lf 35738222010401)) (node (lf 62129454243881) (lf 666607515668217864) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424553) (lf 8560280149878373056580) (lf 3424553) (lf 3424553))) (node (node (lf 1319055) (lf 9298140883638609985564) (lf 1319055) (lf 1319055)) (node (lf 12175256455500754599946) (lf 14965620748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 990883183660941324) (lf 7718199347) (lf 7718199347)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 900827138327379996) (lf 4630585349) (lf 4630585349)) (node (lf 92484965266054652776169490) (lf 9150666020136072118318) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116066455) (lf 122610311200810) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 9002920916466635718676) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892968591) (lf 7084252365015470014480) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136297) (lf 7379562422871689527354) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 1098986069003329604) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 9003001997752602951730) (lf 17249018097) (lf 17249018097))) (node (node (lf 101165808402568) (lf 6862972507520915324956) (lf 101165808402568) (lf 101165808402568)) (node (lf 1614019) (lf 9298276015816687157320) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 891787497708011528) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227955) (lf 1098999263142969436) (lf 3227955) (lf 3227955))) (node (node (lf 4362346513) (lf 1080962874132037672) (lf 4362346513) (lf 4362346513)) (node (lf 43435743043599) (lf 12818677772) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 990899676335603724) (lf 68727597867061) (lf 68727597867061)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 1135006070465789987) (lf 10134560903) (lf 10134560903)) (node (lf 33538930286643) (lf 8265006135112823734324) (lf 33538930286643) (lf 33538930286643)) (node (lf 1794139) (lf 1044940128856637490) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 828753594928267302) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422773267) (lf 1134986279256391696) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 9298239979323086733370) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 1099000918181838922) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 8117513249515194957880) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 8264961085922410414108) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 9298276037806919712880) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 945830694041911304) (lf 1957999) (lf 1957999)) (lf 3522875)) (node (node (lf 15302295684) (lf 1135009369000722472) (lf 15302295684) (lf 15302295684)) (node (lf 1974473) (lf 105013293056020) (lf 1974473) (lf 1974473)) (node (lf 1135041812513980596) (lf 8117315071340380995604) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3342697))) (node (node (node (lf 9731907719) (lf 1080969471201902627) (lf 9731907719) (lf 9731907719)) (node (lf 12148170901) (lf 8855401024664405458996) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956382669815962) (lf 1098983324787834936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 909407) (lf 1098976173398310954) (lf 909407) (lf 909407))) (node (node (lf 10537312403) (lf 7379535378184181071888) (lf 10537312403) (lf 10537312403)) (node (lf 35738221977629) (lf 8265105220901695832128) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274567) (lf 1099005867393450088) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 990907372917112892) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084564) (lf 9150449837458353291292) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57729259970569) (lf 1004418174752014344) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657395039200723048) (lf 9002956938666584981512) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260741)) (node (node (lf 57727112241161) (lf 1117005965339246632) (lf 57727112241161) (lf 57727112241161)) (node (lf 981902380672499858) (lf 1044916484390510612) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 7453286327881157722132) (lf 16577781975) (lf 16577781975)) (lf 3424627)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 1974447) (lf 6863008546213539004462) (lf 1974447) (lf 1974447)) (node (lf 7852499013) (lf 1098969576328912934) (lf 7852499013) (lf 7852499013)) (node (lf 9445854497302812360888) (lf 7305793440084505690132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140973575) (lf 1117010368419266646) (lf 1140973575) (lf 1140973575)) (node (lf 100617327796375) (lf 9150449851752004452406) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 1004413780731969604) (lf 15101304989) (lf 15101304989)) (node (lf 8658067553) (lf 7231952437086679138354) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429905047) (lf 810733698323644444) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 8855401035659521736776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642281) (lf 8117233999950018412552) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195179) (lf 9003056050843736145988) (lf 3195179) (lf 3195179))) (node (node (lf 1269903) (lf 9298239962830412316700) (lf 1269903) (lf 1269903)) (node (lf 15772278987) (lf 12818284556) (lf 15772278987) (lf 15772278987)) (node (lf 16443662547) (lf 1098976173398310924) (lf 16443662547) (lf 16443662547)) (lf 3490127))) (node (node (node (lf 10000343173) (lf 109955995164712) (lf 10000343173) (lf 10000343173)) (node (lf 102816619602099) (lf 8264961099116549947444) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553853078) (lf 134148203995178) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 990873289130475540) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143082815497) (lf 9150287701274697891856) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023593) (lf 8855301948771138011194) (lf 66524816023593) (lf 66524816023593)) (node (lf 942181) (lf 1044943978019749958) (lf 942181) (lf 942181)) (node (lf 9482761497348356702400) (lf 990893079265771576) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 3959660571) (lf 7379508363183486566428) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 9002812823478508863496) (lf 7315742795) (lf 7315742795)) (lf 3375413)) (node (node (lf 10805813393) (lf 864791188308672552) (lf 10805813393) (lf 10805813393)) (node (lf 13893198023) (lf 134148203995148) (lf 13893198023) (lf 13893198023)) (node (lf 112434676557187077582389300) (lf 1044943972181000204) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 900827140072210486) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299827) (lf 7600959377255090946100) (lf 64325524299827) (lf 64325524299827)) (node (lf 104575551798932480008470554) (lf 1098976173398679602) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141304224719069) (lf 882796790993616934) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10403094675) (lf 7379508356586416799760) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 8043681241621995257920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 1098993770618060882) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 9003056044246666379320) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 7084387479601361141788) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486430125394151096454) (lf 666607518017028104) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449731119) (lf 1098953083654209544) (lf 7449731119) (lf 7449731119)) (lf 3326269)) (node (node (lf 30239724199943) (lf 1008911876090232872) (lf 30239724199943) (lf 30239724199943)) (node (lf 1974417) (lf 882786897200971796) (lf 1974417) (lf 1974417)) (node (lf 8121147479) (lf 81367887331348) (lf 8121147479) (lf 8121147479)) (lf 3260781))) (node (node (node (lf 13490069641) (lf 1116998268757762112) (lf 13490069641) (lf 13490069641)) (node (lf 16443187381) (lf 9150566944242804670516) (lf 16443187381) (lf 16443187381)) (node (lf 53332555816989) (lf 107758515421244) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 107756703416362) (lf 2105583) (lf 2105583))) (node (node (lf 12147990677) (lf 7600923328666862616592) (lf 12147990677) (lf 12147990677)) (node (lf 11658900734477227950108) (lf 8265123235300205346880) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040927463) (lf 666607512983797768) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 120953527566396) (lf 3473693) (lf 3473693))) (node (node (lf 120957017759892) (lf 8043681221830785957916) (lf 120957017759892) (lf 120957017759892)) (node (lf 128106595147973) (lf 105012488142856) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974511) (lf 9003056017858387312648) (lf 1974511) (lf 1974511)) (lf 3211591)) (node (node (lf 10920940896786378440712) (lf 1117010363385823272) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 761939) (lf 122605479493652) (lf 761939) (lf 761939)) (node (lf 2039929) (lf 9002812830075578630164) (lf 2039929) (lf 2039929)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 878307490117713936) (lf 1204359) (lf 1204359)) (node (lf 1974417) (lf 9297996778346138517550) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 12818284586) (lf 1761367) (lf 1761367)) (node (lf 1153058410180968632) (lf 882786898073387028) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5301723143) (lf 1080987068958376032) (lf 5301723143) (lf 5301723143)) (node (lf 9076653869361651826838) (lf 9298059833138968330294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1004423676336767044) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 945853783786094642) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805747849) (lf 900805692213231644) (lf 10805747849) (lf 10805747849)) (node (lf 12953526433) (lf 8855419050058031251528) (lf 12953526433) (lf 12953526433)) (node (lf 108807456308923179341512744) (lf 747672307753074696) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326251) (lf 1044943972449714246) (lf 3326251) (lf 3326251))) (node (node (lf 1564823) (lf 1008901980485435432) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 107758515421196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 1044936275599491084) (lf 16846315731) (lf 16846315731)) (lf 3277145))) (node (node (node (lf 13221666949) (lf 136347495456808) (lf 13221666949) (lf 13221666949)) (node (lf 133603213615283) (lf 7379535397975390371892) (lf 133603213615283) (lf 133603213615283)) (node (lf 991319) (lf 122607492366386) (lf 991319) (lf 991319)) (node (lf 16846250171) (lf 1098959680724369428) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187983) (lf 837748699420753936) (lf 1187983) (lf 1187983)) (node (lf 136901614297269) (lf 8265042167208377647162) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892581) (lf 1098987168514957382) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 7305793459875714990136) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 8855247889082935050268) (lf 10537361555) (lf 10537361555)) (node (lf 47834058006599) (lf 9150593984532266614870) (lf 47834058006599) (lf 47834058006599)) (node (lf 137454927306954) (lf 7748461248061741924360) (lf 137454927306954) (lf 137454927306954)) (lf 3424567)) (node (node (lf 1581217) (lf 1080963973643681832) (lf 1581217) (lf 1581217)) (node (lf 16040714383) (lf 81370236141588) (lf 16040714383) (lf 16040714383)) (node (lf 139104933028069) (lf 120953527566348) (lf 139104933028069) (lf 139104933028069)) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 963877535123947578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864341) (lf 9150485879449511854132) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 882810542673657912) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105000128732) (lf 91266713354278) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14161207443) (lf 8855247882485865283600) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078618) (lf 9298059838636526469184) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564549) (lf 120953527591004) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 945863679390810172) (lf 3326221) (lf 3326221))) (node (node (lf 51129237020685) (lf 8855274910680699322396) (lf 51129237020685) (lf 51129237020685)) (node (lf 4899528773) (lf 828737102455177224) (lf 4899528773) (lf 4899528773)) (node (lf 16040911023) (lf 8560172030501967134728) (lf 16040911023) (lf 16040911023)) (lf 3440961)) (node (node (lf 127005875364007) (lf 963880277192015912) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107619411) (lf 909808494965243924) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 990873288056324116) (lf 7986798647) (lf 7986798647)) (lf 3375473))) (node (node (node (lf 5033271307) (lf 963880284506996808) (lf 5033271307) (lf 5033271307)) (node (lf 31339772796967) (lf 9298167918430513791028) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 122609640030268) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 891820483057057834) (lf 2056431) (lf 2056431))) (node (node (lf 3691175955) (lf 8855301925681393827856) (lf 3691175955) (lf 3691175955)) (node (lf 516155) (lf 8855446067257749012544) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 882780298318807048) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 134148204101692) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 9298059818845317169180) (lf 778273) (lf 778273)) (node (lf 128106595147913) (lf 1098953083654496264) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990771) (lf 828743699054886924) (lf 1990771) (lf 1990771)) (lf 3342663)) (node (node (lf 10994736874783047434250) (lf 1117012562409111592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241804357) (lf 860285396503117862) (lf 6241804357) (lf 6241804357)) (node (lf 66528306077753) (lf 8117396136133673811988) (lf 66528306077753) (lf 66528306077753)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 11142328850567594852366) (lf 1135039055815114792) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852417045) (lf 1004410480183771174) (lf 7852417045) (lf 7852417045)) (node (lf 136905775554793) (lf 891794094777925652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 111061010333835) (lf 1117002671837872200) (lf 111061010333835) (lf 111061010333835)) (node (lf 93696104730989123407855638) (lf 7379535399074901999670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305051) (lf 134148203733052) (lf 15101305051) (lf 15101305051)) (node (lf 2023615) (lf 1044943972181000234) (lf 2023615) (lf 2023615))) (node (node (lf 1237127) (lf 9150485859658302554128) (lf 1237127) (lf 1237127)) (node (lf 1564855) (lf 9298276011418640646208) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 666607514460258312) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 8117513256112264724548) (lf 3227943) (lf 3227943))) (node (node (lf 86441664369572614215221262) (lf 9298122869240100470812) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1044945627757707400) (lf 105014500835340) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986896947) (lf 828753594659684364) (lf 7986896947) (lf 7986896947)) (lf 3244363))) (node (node (node (lf 1089541) (lf 85766403588124) (lf 1089541) (lf 1089541)) (node (lf 63225878454323) (lf 9298059828740921819182) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426781003799) (lf 111063492804650) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615675) (lf 9002902902068126203924) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 6641530507245635469328) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136309) (lf 9298167919530025418806) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 107759388057668) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 9002893911361545863218) (lf 17249050865) (lf 17249050865))) (node (node (lf 87970997764232) (lf 1080949679992406044) (lf 87970997764232) (lf 87970997764232)) (node (lf 581699) (lf 9298167929425630068808) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 828737101985300488) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506479) (lf 9003056058540317540434) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 900818886352863272) (lf 2214830097) (lf 2214830097)) (node (lf 14765605060) (lf 120952655151116) (lf 14765605060) (lf 14765605060)) (node (lf 8389566579) (lf 891820483057057804) (lf 8389566579) (lf 8389566579)) (lf 3539291))) (node (node (node (lf 4764803079) (lf 900827139937992756) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376486105234) (lf 7379562419573154644020) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 991305) (lf 1004418177570586674) (lf 991305) (lf 991305)) (node (lf 68727329366109) (lf 801731997163995174) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5570207763) (lf 1008885487810969616) (lf 5570207763) (lf 5570207763)) (node (lf 16711622837) (lf 9298140900131284402234) (lf 16711622837) (lf 16711622837)) (node (lf 1990887) (lf 1004423676739420234) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 882806689282687032) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 7379517370382741323804) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 9150666047623862812768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868458) (lf 882780298319200264) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3359035)) (node (node (lf 417827) (lf 1008908577555300392) (lf 417827) (lf 417827)) (node (lf 1695889) (lf 860288693830090772) (lf 1695889) (lf 1695889)) (node (lf 9298276040563618513076) (lf 6789149498030877360148) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3178857))) (node (node (node (lf 9740205138888510980100) (lf 1008911876090232867) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416622771) (lf 9150512901047276126260) (lf 12416622771) (lf 12416622771)) (node (lf 8191345281055680184474) (lf 105015709368376) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 1044926380263669798) (lf 1007735) (lf 1007735))) (node (node (lf 1946329107) (lf 9150404794865009737744) (lf 1946329107) (lf 1946329107)) (node (lf 33539064504349) (lf 9150512907644345892928) (lf 33539064504349) (lf 33539064504349)) (node (lf 2007269) (lf 127550597431391) (lf 2007269) (lf 2007269)) (node (lf 3522833) (lf 1044943972181000252) (lf 3522833) (lf 3522833))) (node (node (lf 121506572230805) (lf 7896071240443822080028) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259986953) (lf 1004410478170505224) (lf 57729259986953) (lf 57729259986953)) (node (lf 70926084186217) (lf 891787500258377736) (lf 70926084186217) (lf 70926084186217)) (lf 3178821)) (node (node (lf 1035927981531652230) (lf 1135017065582231592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410953375891) (lf 990873288258060308) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 801722101559345172) (lf 16712130743) (lf 16712130743)) (lf 3506545)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 1071961176664227982) (lf 8855247898978539700270) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 958533) (lf 105014501408806) (lf 958533) (lf 958533)) (node (lf 141303956283577) (lf 1044916484390223892) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1206980094371930122) (lf 981902379597906006) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 135802102669491) (lf 7600923349557583544374) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853149) (lf 891820484734795844) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 1099005860212703274) (lf 2105473) (lf 2105473))) (node (node (lf 14429642899) (lf 8265123208911926280208) (lf 14429642899) (lf 14429642899)) (node (lf 70922862567481) (lf 9298086864632337252424) (lf 70922862567481) (lf 70922862567481)) (node (lf 66528037642341) (lf 7231790284410349322248) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457321) (lf 990899677409542212) (lf 3457321) (lf 3457321))) (node (node (lf 1564833) (lf 9150593952646429409308) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 105015306240012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111830139851395719213236274) (lf 1044926379994693644) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3408207))) (node (node (node (lf 1409392645) (lf 963877533110681628) (lf 1409392645) (lf 1409392645)) (node (lf 92487031319406406334308386) (lf 7084369478396991160372) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553951430) (lf 127556167467050) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 8117513229723985657876) (lf 16980599027) (lf 16980599027))) (node (node (lf 7600842263877932630150) (lf 7379400270195359711248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953542185) (lf 7600923351756606799930) (lf 35737953542185) (lf 35737953542185)) (node (lf 12987084341976450695200) (lf 1099000917779185732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 9003056040948131495986) (lf 17249018081) (lf 17249018081))) (node (node (lf 101165808386184) (lf 7379481341585722294300) (lf 101165808386184) (lf 101165808386184)) (node (lf 1630403) (lf 8265105228598277226574) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465800) (lf 1044909887320309768) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277107) (lf 1099005860212736104) (lf 3277107) (lf 3277107))) (node (node (lf 6509830161) (lf 1116991671687872552) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339946054) (lf 7248535564) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121131061) (lf 1044942872669356044) (lf 8121131061) (lf 8121131061)) (lf 3375457))) (node (node (node (lf 11208302727) (lf 1135006070465912884) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 8855301945472603127860) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278219) (lf 105015306715186) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 7231952430489609371686) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 9150368766067990708240) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 9298276008120105762874) (lf 33539064487979) (lf 33539064487979)) (node (lf 1089999768121016514) (lf 1004423677276291154) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227913) (lf 9002956965054864048184) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 8855256896282189807644) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393151111) (lf 107764958093380) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 990866690986704904) (lf 7584211023) (lf 7584211023)) (lf 3178813)) (node (node (lf 1368103) (lf 900825483422728232) (lf 1368103) (lf 1368103)) (node (lf 1646737) (lf 81370236289044) (lf 1646737) (lf 1646737)) (node (lf 1135043461982748852) (lf 9002758786880050085908) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3178861))) (node (node (node (lf 13490004103) (lf 1080969471201927232) (lf 13490004103) (lf 13490004103)) (node (lf 16443154611) (lf 9150548929844295155764) (lf 16443154611) (lf 16443154611)) (node (lf 1810525) (lf 1098979471933562936) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 101159096746026) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12147925139) (lf 9150422809263519252496) (lf 12147925139) (lf 12147925139)) (node (lf 68723839311925) (lf 8855401031261475225664) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274535) (lf 134153237332076) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 115455969345596) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489084564) (lf 9298023790048298139676) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 7047028745) (lf 990866691188293640) (lf 7047028745) (lf 7047028745)) (node (lf 1657395039200706664) (lf 8560280116893024223240) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3293509)) (node (node (lf 57728185999369) (lf 1135020364117164072) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089988771729391762) (lf 1044957719029415956) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 8117369114535909539860) (lf 16577781943) (lf 16577781943)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 12953444497) (lf 9297978763947629002798) (lf 12953444497) (lf 12953444497)) (node (lf 6241689621) (lf 1099000915765919782) (lf 6241689621) (lf 6241689621)) (node (lf 1153058410315284664) (lf 7748515297854340235284) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3154255887) (lf 1135024766928781398) (lf 3154255887) (lf 3154255887)) (node (lf 7010591510958326464662) (lf 9298023804341949300790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 945863686705791044) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 8560118010396182773810) (lf 8658067521) (lf 8658067521))) (node (node (lf 10134659209) (lf 819740897712603164) (lf 10134659209) (lf 10134659209)) (node (lf 96718788228421268288241696) (lf 9150548940839411433544) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129453998121) (lf 8559955857719852957704) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244331) (lf 1098986069003436100) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 9298275991627431346204) (lf 1564827) (lf 1564827)) (node (lf 13893197963) (lf 6375833612) (lf 13893197963) (lf 13893197963)) (node (lf 16443662515) (lf 101159096745996) (lf 16443662515) (lf 16443662515)) (lf 3539279))) (node (node (node (lf 1122437) (lf 117660831105064) (lf 1122437) (lf 1122437)) (node (lf 100617462112403) (lf 8855256909476329340980) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 860288695843356722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 9003001981259928535060) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224996691971784716) (lf 9297861653864642740240) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11511308769138242388008) (lf 9150449853951027707962) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 942187) (lf 1044957722384859206) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 1044936275599523896) (lf 3162371) (lf 3162371))) (node (node (lf 6107144219) (lf 7600869292068403839004) (lf 6107144219) (lf 6107144219)) (node (lf 11953940559313576148996) (lf 9150566962934502342742) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742763) (lf 7231952413996934955016) (lf 7315742763) (lf 7315742763)) (lf 3391797)) (node (node (lf 12953329821) (lf 900819985864507432) (lf 12953329821) (lf 12953329821)) (node (lf 13893197967) (lf 134155384815628) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028083) (lf 1098989367538040844) (lf 139104933028083) (lf 139104933028083)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 963877534855512118) (lf 11208417415) (lf 11208417415)) (node (lf 64324987412501) (lf 7896107282434980642868) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961242) (lf 1099000916571226162) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606975708) (lf 891803990382575654) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013707411) (lf 7600869285471334072336) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109979) (lf 8265042170506912530496) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 1099000918718709842) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 1098979471933669432) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477269) (lf 7379535384781250838556) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466154191170060422) (lf 1004384089891045384) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194347) (lf 7305793433487435923464) (lf 16175194347) (lf 16175194347)) (lf 3350935)) (node (node (lf 56628540203047) (lf 1080969471201902632) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079625) (lf 1004410478975811604) (lf 16175079625) (lf 16175079625)) (node (lf 8121147447) (lf 882786895388819476) (lf 8121147447) (lf 8121147447)) (lf 3309933))) (node (node (node (lf 900799099506311300) (lf 1116999922857476160) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16443154581) (lf 9298140896832749518900) (lf 16443154581) (lf 16443154581)) (node (lf 8389369947) (lf 122608700391484) (lf 8389369947) (lf 8389369947)) (node (lf 2105567) (lf 111055640952874) (lf 2105567) (lf 2105567))) (node (node (lf 12147925125) (lf 7896071233846752313360) (lf 12147925125) (lf 12147925125)) (node (lf 11658900736126696718364) (lf 8855419045659984740416) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16577798375) (lf 747672307484426248) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 1098999263142838332) (lf 3490077) (lf 3490077))) (node (node (lf 270359) (lf 8265042150715703230492) (lf 270359) (lf 270359)) (node (lf 110514274869385) (lf 74774039224328) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248952553) (lf 1098953083654602760) (lf 17248952553) (lf 17248952553)) (lf 3227975)) (node (node (lf 1333122668064743432) (lf 1135024762163740712) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 680005) (lf 1098983322371915796) (lf 680005) (lf 680005)) (node (lf 8121147497) (lf 828743699323617300) (lf 8121147497) (lf 8121147497)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 900827137522073616) (lf 1597575) (lf 1597575)) (node (lf 131954281660560) (lf 8265006131814288850990) (lf 131954281660560) (lf 131954281660560)) (node (lf 5839151175) (lf 107764957872170) (lf 5839151175) (lf 5839151175)) (node (lf 2056315) (lf 9002893894868871446548) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 1117015865977405536) (lf 5301985295) (lf 5301985295)) (node (lf 9076653868811560468630) (lf 9150512902146787754038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1044942878508122180) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 1044932977064640562) (lf 8657969249) (lf 8657969249))) (node (node (lf 12416458901) (lf 927827290380107804) (lf 12416458901) (lf 12416458901)) (node (lf 17248559289) (lf 9150566955237920948296) (lf 17248559289) (lf 17248559289)) (node (lf 108807751456828358694338600) (lf 6567788562548890320904) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359023) (lf 1098987168515063878) (lf 3359023) (lf 3359023))) (node (node (lf 1826967) (lf 1116988373152940072) (lf 1826967) (lf 1826967)) (node (lf 1663173) (lf 122608700391436) (lf 1663173) (lf 1663173)) (node (lf 16846315699) (lf 107756703416332) (lf 16846315699) (lf 16846315699)) (lf 3359067))) (node (node (node (lf 1613957) (lf 138546786926627) (lf 1613957) (lf 1613957)) (node (lf 133603213631667) (lf 8264979113515059462196) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510272585) (lf 882810542271004722) (lf 6510272585) (lf 6510272585)) (node (lf 16846119099) (lf 828753594659717158) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187977) (lf 864770297587630096) (lf 1187977) (lf 1187977)) (node (lf 12953526455) (lf 8855337977568157040698) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 1099000917913403462) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 7453367412465659838520) (lf 3227907) (lf 3227907))) (node (node (lf 10537361547) (lf 9150395794262824747036) (lf 10537361547) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 8855446081551400173658) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930667) (lf 8117396129536604045320) (lf 68727060930667) (lf 68727060930667)) (lf 3473719)) (node (node (lf 1843361) (lf 1116992771199516712) (lf 1843361) (lf 1843361)) (node (lf 8781650092016033906830) (lf 122605478952980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 1098999263142838284) (lf 139104933028021) (lf 139104933028021)) (lf 3228003))) (node (node (node (lf 1122313) (lf 900827140743299136) (lf 1122313) (lf 1122313)) (node (lf 64325524299797) (lf 9298059832039456702516) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439131) (lf 882806688410271800) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754468896988) (lf 1098969576328626214) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 12013756563) (lf 9150395787665754980368) (lf 12013756563) (lf 12013756563)) (node (lf 137451705688218) (lf 7896134310629814681664) (lf 137451705688218) (lf 137451705688218)) (node (lf 16443580645) (lf 122610311331932) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 990899676335603772) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569877) (lf 9150422815860589019164) (lf 51131384569877) (lf 51131384569877)) (node (lf 57729259987013) (lf 860288693024784392) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040714415) (lf 882780301003620360) (lf 16040714415) (lf 16040714415)) (lf 3473729)) (node (node (lf 100067236438150) (lf 981894675969933352) (lf 100067236438150) (lf 100067236438150)) (node (lf 7718232147) (lf 1004413777510744084) (lf 7718232147) (lf 7718232147)) (node (lf 7986667575) (lf 1044916484390076436) (lf 7986667575) (lf 7986667575)) (lf 3408241))) (node (node (node (lf 2885902347) (lf 981894683016511560) (lf 2885902347) (lf 2885902347)) (node (lf 31339772796951) (lf 9150666023434607001652) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510321693) (lf 120952655151164) (lf 6510321693) (lf 6510321693)) (node (lf 2056415) (lf 909834881834975274) (lf 2056415) (lf 2056415))) (node (node (lf 5838659603) (lf 9150449830861283524624) (lf 5838659603) (lf 5838659603)) (node (lf 516151) (lf 9150593972437638709312) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 891787497707765768) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 7453376426261984362564) (lf 3490079) (lf 3490079))) (node (node (lf 221207) (lf 8265069172313467502620) (lf 221207) (lf 221207)) (node (lf 15638012101) (lf 1099000913752653832) (lf 15638012101) (lf 15638012101)) (node (lf 7986913395) (lf 81367887151116) (lf 7986913395) (lf 7986913395)) (lf 3424585)) (node (node (lf 10994736881380117200906) (lf 1080987063388209192) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852499027) (lf 860288695038050342) (lf 7852499027) (lf 7852499027)) (node (lf 8121131065) (lf 8560117993903508357140) (lf 8121131065) (lf 8121131065)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 11142328850567594819598) (lf 1135043453861691432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 761925) (lf 1004418176765280294) (lf 761925) (lf 761925)) (node (lf 136905775554745) (lf 909808493555843092) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944059559947) (lf 1135017070347386952) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730989123407757334) (lf 8264979114614571089974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 134148203995196) (lf 139103322218715) (lf 139103322218715)) (node (lf 1958111) (lf 1098989367538040874) (lf 1958111) (lf 1958111))) (node (node (lf 1499287) (lf 9298059812248247402512) (lf 1499287) (lf 1499287)) (node (lf 1564847) (lf 8043708267617806041160) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 6567707497755597504520) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 945863681135755332) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 8265123215508996046876) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 122606686879756) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 91263491948556) (lf 8255332435) (lf 8255332435)) (lf 3293515))) (node (node (node (lf 872488965) (lf 810733699330375708) (lf 872488965) (lf 872488965)) (node (lf 63225878470707) (lf 9150512897748741242926) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426780905495) (lf 122609640030250) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255332443) (lf 8560199058696801173524) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745222791) (lf 6715317483540607893520) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558569) (lf 9150666024534118629430) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 122608700719172) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 9002902918560800620594) (lf 17249050849) (lf 17249050849))) (node (node (lf 101165808402580) (lf 1116978477548240924) (lf 101165808402580) (lf 101165808402580)) (node (lf 614467) (lf 9150666034429723279432) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 74770817564680) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522863) (lf 1098993765584830546) (lf 3522863) (lf 3522863))) (node (node (lf 4362346525) (lf 927840484519739432) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 122610311200780) (lf 1695823) (lf 1695823)) (node (lf 7852679221) (lf 909834881834975244) (lf 7852679221) (lf 7852679221)) (lf 3178845))) (node (node (node (lf 4765048839) (lf 963877534721294388) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376620322962) (lf 7600923348458071916596) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8120967241) (lf 990896933328093234) (lf 8120967241) (lf 8120967241)) (node (lf 68727329366077) (lf 8560090982201348735014) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422740499) (lf 1080943082922639376) (lf 3422740499) (lf 3422740499)) (node (lf 16711688377) (lf 9150593969139103825978) (lf 16711688377) (lf 16711688377)) (node (lf 1892547) (lf 122609103372362) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 9002893914660080746552) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 7600878299267658596380) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 9298240000213807661152) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441399517284) (lf 891787497708158984) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391803)) (node (node (lf 1482885) (lf 1080966172666970152) (lf 1482885) (lf 1482885)) (node (lf 15101190345) (lf 1004403881905946644) (lf 15101190345) (lf 15101190345)) (node (lf 1135043461982863540) (lf 747678906030800916) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3211625))) (node (node (node (lf 79791760605864921497911300) (lf 1008911876090257472) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716973740181) (lf 9298086853637220974644) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675162) (lf 101162318291000) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 9003056034351061729318) (lf 1007727) (lf 1007727))) (node (node (lf 3557007381) (lf 9297978747454954586128) (lf 3557007381) (lf 3557007381)) (node (lf 68723570860085) (lf 9298086860234290741312) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876165) (lf 1099005865245966440) (lf 1876165) (lf 1876165)) (node (lf 3391763) (lf 1098987168514752572) (lf 3391763) (lf 3391763))) (node (node (lf 121506840682645) (lf 8265006121918684200988) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047028805) (lf 891817738707189768) (lf 7047028805) (lf 7047028805)) (node (lf 1657386792662171752) (lf 9002920909869565952008) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195205)) (node (node (lf 31338833174537) (lf 1008919572671741992) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361344659) (lf 1004423673115541524) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880279) (lf 7231925398996240449556) (lf 16577880279) (lf 16577880279)) (lf 3539313)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1581231) (lf 9150395804158429397038) (lf 1581231) (lf 1581231)) (node (lf 565269) (lf 122606687453222) (lf 565269) (lf 565269)) (node (lf 136905641238713) (lf 81371108704276) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1206980094170578948) (lf 1008923977362178134) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 1004411581708681284) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 134148204101674) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159239) (lf 9150593946049359642640) (lf 12282159239) (lf 12282159239)) (node (lf 70922862567457) (lf 8043744296414825070664) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129454227497) (lf 7305577260705321746440) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506473) (lf 9003002007648207601732) (lf 3506473) (lf 3506473))) (node (node (lf 1826977) (lf 9298167905236374257692) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 122607492284428) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577896691) (lf 134148203560972) (lf 16577896691) (lf 16577896691)) (lf 3440975))) (node (node (node (lf 4630618117) (lf 1008913529384468508) (lf 4630618117) (lf 4630618117)) (node (lf 92487031301390908245950482) (lf 7379517383576880857140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 12818677802) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 9002956945263654748180) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187857) (lf 8264843985735028801552) (lf 1187857) (lf 1187857)) (node (lf 66524816023605) (lf 7896071256936496496698) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564941984) (lf 1004418178912763974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249018049) (lf 1098976173398786098) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 6862999529118679597084) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9150548944137946316878) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449416) (lf 6789203534629336137736) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3309875)) (node (node (lf 6510092321) (lf 1135006070465789992) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339945998) (lf 14966161420) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389566565) (lf 107759387836428) (lf 8389566565) (lf 8389566565)) (lf 3408225))) (node (node (node (lf 13355786375) (lf 1135014320561684532) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 9150449850652492824628) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072629275) (lf 122607492759602) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672121417788) (lf 828753598149492774) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82814444134824463330082835) (lf 6715425569931664982032) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33539064422427) (lf 7600959383852160712768) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876069) (lf 1044957723190165586) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 8560280143281303289912) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 9150404801462079504412) (lf 1286173) (lf 1286173)) (node (lf 8486466157489772093634) (lf 105012487356424) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 1044909887320457224) (lf 7584210991) (lf 7584210991)) (lf 3277117)) (node (node (lf 30239724216359) (lf 927847081589604392) (lf 30239724216359) (lf 30239724216359)) (node (lf 1974497) (lf 122605479100436) (lf 1974497) (lf 1974497)) (node (lf 2023543) (lf 801722100888190996) (lf 2023543) (lf 2023543)) (lf 3195245))) (node (node (node (lf 9731907717) (lf 1080971125838446656) (lf 9731907717) (lf 9731907717)) (node (lf 134702322573461) (lf 9298122882434240004148) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321755) (lf 1099000916973879352) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 882806686598234154) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626131) (lf 9297996761853464100880) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311901) (lf 9150548936441364922432) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 134148204101727) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 1098993765584617532) (lf 3375389) (lf 3375389))) (node (node (lf 120957017759898) (lf 7600959364060951412764) (lf 120957017759898) (lf 120957017759898)) (node (lf 12101532526851584983048) (lf 1004423672310235144) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16175194345) (lf 9003001974662858768392) (lf 16175194345) (lf 16175194345)) (lf 3342661)) (node (node (lf 1333122668064743462) (lf 1008923970718318632) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1089990970752647314) (lf 105013293449236) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 8560090972305744085012) (lf 16577650871) (lf 16577650871)) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 1581201) (lf 7084387489496965791790) (lf 1581201) (lf 1581201)) (node (lf 7852498965) (lf 105015306240042) (lf 7852498965) (lf 7852498965)) (node (lf 1121531563521933496) (lf 8117450179329202356244) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301739535) (lf 1008926176385433690) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925158) (lf 8855337975369133785142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 1004418178778546244) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 9002839868166017318962) (lf 8658034801) (lf 8658034801))) (node (node (lf 12416376981) (lf 837755296490520604) (lf 12416376981) (lf 12416376981)) (node (lf 11806492703664705601568) (lf 9298122893429356281928) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500509225) (lf 666607518889443336) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260715) (lf 7748542346939895201862) (lf 3260715) (lf 3260715))) (node (node (lf 1826971) (lf 837765192095219752) (lf 1826971) (lf 1826971)) (node (lf 14698504331) (lf 14965768204) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 882806686598234124) (lf 16577880275) (lf 16577880275)) (lf 3178841))) (node (node (node (lf 13221568645) (lf 123158389325864) (lf 13221568645) (lf 13221568645)) (node (lf 133602945179827) (lf 9150404814656219037748) (lf 133602945179827) (lf 133602945179827)) (node (lf 794711) (lf 1004403883919212594) (lf 794711) (lf 794711)) (node (lf 16846315707) (lf 1044916484659019796) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971784712) (lf 810727101253877776) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 106115288719541) (lf 9298023806540972556346) (lf 106115288719541) (lf 106115288719541)) (node (lf 942115) (lf 108858899685446) (lf 942115) (lf 942115)) (node (lf 3187075) (lf 101162318004280) (lf 3187075) (lf 3187075))) (node (node (lf 3959644179) (lf 7896017197248293535772) (lf 3959644179) (lf 3959644179)) (node (lf 1026930679425286276) (lf 9298140915524447191126) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181262891) (lf 7305739390291907379208) (lf 7181262891) (lf 7181262891)) (lf 3424565)) (node (node (lf 15100813469) (lf 927841584031383592) (lf 15100813469) (lf 15100813469)) (node (lf 16040714439) (lf 860278798225293332) (lf 16040714439) (lf 16040714439)) (node (lf 136905641320629) (lf 1098993765584617484) (lf 136905641320629) (lf 136905641320629)) (lf 3539297))) (node (node (node (lf 13355901063) (lf 1008913531129298998) (lf 13355901063) (lf 13355901063)) (node (lf 33538930286613) (lf 8265042163909842763828) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 105015708975160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754468946164) (lf 945847186716327974) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14161191059) (lf 7896017190651223769104) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454618) (lf 8855337980866691924032) (lf 104466155454618) (lf 104466155454618)) (node (lf 7852630117) (lf 1044956072647655516) (lf 7852630117) (lf 7852630117)) (node (lf 3260685) (lf 891820483057057852) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477261) (lf 7600896313666168111132) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486466157489704943750) (lf 105012487602184) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 7748515291257270468616) (lf 16175194343) (lf 16175194343)) (lf 3375425)) (node (node (lf 88859811120682653817520134) (lf 1116998268757737512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1080987069697294480) (lf 891794096455729172) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986896983) (lf 891794094777778196) (lf 7986896983) (lf 7986896983)) (lf 3342701))) (node (node (node (lf 1138699) (lf 1135014321366990912) (lf 1138699) (lf 1138699)) (node (lf 1098979476296319124) (lf 8855446060660679245876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241869853) (lf 108864469516348) (lf 6241869853) (lf 6241869853)) (node (lf 2105535) (lf 127550328635434) (lf 2105535) (lf 2105535))) (node (node (lf 810733704834072708) (lf 8043645186436697161744) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564735) (lf 9150566950839874437184) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 828737101985054728) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 127550597431356) (lf 3522845) (lf 3522845))) (node (node (lf 270351) (lf 8855337961075482624028) (lf 270351) (lf 270351)) (node (lf 15638012103) (lf 122604674187272) (lf 15638012103) (lf 15638012103)) (node (lf 1974505) (lf 81366679191564) (lf 1974505) (lf 1974505)) (lf 3260743)) (node (node (lf 58827831894059) (lf 1008926169741606952) (lf 58827831894059) (lf 58827831894059)) (node (lf 958547) (lf 1099000914557960212) (lf 958547) (lf 958547)) (node (lf 70926621122665) (lf 7231952420594004721684) (lf 70926621122665) (lf 70926621122665)) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 963877532305375248) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 9150449847353957941294) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 107758515421226) (lf 7986667591) (lf 7986667591)) (node (lf 8389615731) (lf 7453376399873705295892) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956875) (lf 1135030264486920288) (lf 9731956875) (lf 9731956875)) (node (lf 1515577) (lf 8265105215404137693238) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 1044942872669577284) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 1098976173398392882) (lf 8657969217) (lf 8657969217))) (node (node (lf 12416360585) (lf 963856087935942684) (lf 12416360585) (lf 12416360585)) (node (lf 1153027620231119008) (lf 9298140907827865796680) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803303) (lf 6789149491433807593480) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408175) (lf 9003056054142271029322) (lf 3408175) (lf 3408175))) (node (node (lf 1564815) (lf 819754091852234792) (lf 1564815) (lf 1564815)) (node (lf 1810635) (lf 122608834625548) (lf 1810635) (lf 1810635)) (node (lf 16309182643) (lf 127550328635404) (lf 16309182643) (lf 16309182643)) (lf 3391835))) (node (node (node (lf 1105927) (lf 138546787147816) (lf 1105927) (lf 1105927)) (node (lf 837769598330101906) (lf 8855274923874838855732) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 8120967255) (lf 882803389875388466) (lf 8120967255) (lf 8120967255)) (node (lf 2072701) (lf 91263491981350) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 900799095143464976) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 9298059835337991585850) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 945866978798223434) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 7748515317645549535288) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 9297969746852769595420) (lf 12550643867) (lf 12550643867)) (node (lf 98530627489893313900199942) (lf 9150593986731289870426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727060930661) (lf 8560117987306438590472) (lf 68727060930661) (lf 68727060930661)) (lf 3506487)) (node (node (lf 15101075617) (lf 1135007169977434152) (lf 15101075617) (lf 15101075617)) (node (lf 1695945) (lf 860285395295158292) (lf 1695945) (lf 1695945)) (node (lf 136905641205941) (lf 1099005860212703244) (lf 136905641205941) (lf 136905641205941)) (lf 3260771))) (node (node (node (lf 22541129293831) (lf 927848738507571264) (lf 22541129293831) (lf 22541129293831)) (node (lf 11363464596172608782356) (lf 7896134304032744914996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 120410684874907) (lf 1004410481391730744) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 882796793678037030) (lf 1056891) (lf 1056891))) (node (node (lf 14161240211) (lf 9297969740255699828752) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 8043708263219759530048) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241477) (lf 1098999263142862940) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 1044942872669356092) (lf 3440913) (lf 3440913))) (node (node (lf 51131384569869) (lf 9297996768450533867548) (lf 51131384569869) (lf 51131384569869)) (node (lf 40136939708425) (lf 105012487749640) (lf 40136939708425) (lf 40136939708425)) (node (lf 8855513644349823500462) (lf 9002893888271801679880) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506497)) (node (node (lf 126456052433063) (lf 1008916274136809512) (lf 126456052433063) (lf 126456052433063)) (node (lf 6107586579) (lf 945860935041040404) (lf 6107586579) (lf 6107586579)) (node (lf 16712130803) (lf 81371108556820) (lf 16712130803) (lf 16712130803)) (lf 3441009))) (node (node (node (lf 5033517067) (lf 1008916280780783688) (lf 5033517067) (lf 5033517067)) (node (lf 65424767508531) (lf 9298239976024551850036) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725987057693) (lf 127550328660028) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 1044942872669356074) (lf 2056383) (lf 2056383))) (node (node (lf 3691175943) (lf 9298023783451228373008) (lf 3691175943) (lf 3691175943)) (node (lf 516143) (lf 9298167925027583557696) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 990866690986311688) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 8117459212916736180292) (lf 3522847) (lf 3522847))) (node (node (lf 221199) (lf 9298086840443081441308) (lf 221199) (lf 221199)) (node (lf 13490495625) (lf 105013292728332) (lf 13490495625) (lf 13490495625)) (node (lf 7852679251) (lf 909808493555515404) (lf 7852679251) (lf 7852679251)) (lf 3539273)) (node (node (lf 1433647) (lf 1117015860944044072) (lf 1433647) (lf 1433647)) (node (lf 6241804309) (lf 105014501015590) (lf 6241804309) (lf 6241804309)) (node (lf 8658034793) (lf 828743702544842772) (lf 8658034793) (lf 8658034793)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 11745419407) (lf 7379508373079091216430) (lf 11745419407) (lf 11745419407)) (node (lf 958557) (lf 1004423674323501094) (lf 958557) (lf 958557)) (node (lf 136905775456441) (lf 945837291111677972) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944059559941) (lf 963883583041880142) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107957927) (lf 9297996782744185028662) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 134155384815676) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958079) (lf 990907372917112874) (lf 1958079) (lf 1958079))) (node (node (lf 1761431) (lf 8265105194513416765456) (lf 1761431) (lf 1761431)) (node (lf 1581121) (lf 8265069196502723313736) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 6789068426640514777096) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326247) (lf 9002956971651933814852) (lf 3326247) (lf 3326247))) (node (node (lf 1319063) (lf 9150566931048665137180) (lf 1319063) (lf 1319063)) (node (lf 12175328519692063694914) (lf 12818137100) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332403) (lf 882796790993436684) (lf 8255332403) (lf 8255332403)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 878307490923020316) (lf 1409359877) (lf 1409359877)) (node (lf 63225878437907) (lf 9150593962542034059310) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 120959097602090) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332411) (lf 909808495837659156) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892706439) (lf 6862891436130552741904) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023607) (lf 9298239977124063477814) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 1098986074036666436) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 9002920932959310135346) (lf 17249050817) (lf 17249050817))) (node (node (lf 101165137297544) (lf 1134992876326158364) (lf 101165137297544) (lf 101165137297544)) (node (lf 680003) (lf 9298239987019668127816) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 882780298319052808) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162419) (lf 9003056064037875679324) (lf 3162419) (lf 3162419))) (node (node (lf 6509830173) (lf 1008905279020367912) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 127556167467020) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389599349) (lf 945863679390810124) (lf 8389599349) (lf 8389599349)) (lf 3277149))) (node (node (node (lf 9597689991) (lf 1116999922052169780) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 7896071253637961613364) (lf 1482805) (lf 1482805)) (node (lf 1549304248956272712) (lf 1004423675128807474) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 68727329235005) (lf 9002812839971183280166) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570224147) (lf 1116971880478474256) (lf 5570224147) (lf 5570224147)) (node (lf 1116998273120780468) (lf 9298167921729048674362) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 1098989367538212938) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 8560181064089500958776) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 7896026204447548293148) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 9298276029010826690656) (lf 113812943986823) (lf 113812943986823)) (node (lf 1639378441600868452) (lf 909801896486076424) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3506491)) (node (node (lf 1876149) (lf 1116994970222805032) (lf 1876149) (lf 1876149)) (node (lf 1843401) (lf 81368088805396) (lf 1843401) (lf 1843401)) (node (lf 1117027414004498612) (lf 7231871355800711905300) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3309929))) (node (node (node (lf 9740205152082650513412) (lf 1008913531800387648) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702591025331) (lf 8265105214304626065460) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029609626) (lf 122607895412792) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 974959) (lf 1098969576329019430) (lf 974959) (lf 974959))) (node (node (lf 10182836931262867980292) (lf 7084387473004291375120) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860061) (lf 8043744292016778559552) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 1099005860212703327) (lf 1892455) (lf 1892455)) (node (lf 3490067) (lf 1098989367538040892) (lf 3490067) (lf 3490067))) (node (node (lf 87971467575444) (lf 8855301932278463594524) (lf 87971467575444) (lf 87971467575444)) (node (lf 4899512329) (lf 1004413776705437704) (lf 4899512329) (lf 4899512329)) (node (lf 1657395039200723052) (lf 8560235080896750436360) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3227973)) (node (node (lf 57728185999399) (lf 1080977167783411752) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970954113218) (lf 1044940126843371540) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 7305712375291212873748) (lf 16577880247) (lf 16577880247)) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1433745) (lf 9297969756748374245422) (lf 1433745) (lf 1433745)) (node (lf 958485) (lf 1098983323579875366) (lf 958485) (lf 958485)) (node (lf 1153058410315284712) (lf 1098959680723976212) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1206980094371930116) (lf 1080981571400237142) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 135802102669479) (lf 8855301946572114755638) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980386013) (lf 909834883244310596) (lf 16980386013) (lf 16980386013)) (node (lf 8658067569) (lf 828760191998033970) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642887) (lf 9150666003643397701648) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779568160) (lf 8265105225299742343240) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642313) (lf 7748299118475156291592) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 1044942872938086468) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 9150666010240467468316) (lf 1269911) (lf 1269911)) (node (lf 14698537163) (lf 105015708942348) (lf 14698537163) (lf 14698537163)) (node (lf 16846332147) (lf 882803388063301644) (lf 16846332147) (lf 16846332147)) (lf 3457359))) (node (node (node (lf 4630683653) (lf 107215269134376) (lf 4630683653) (lf 4630683653)) (node (lf 92487031319405306755432466) (lf 7600878312461798129716) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 134153237332010) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 8560280123490093989908) (lf 16980599003) (lf 16980599003))) (node (node (lf 9346855575561) (lf 8855139796094808195088) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279119913) (lf 8265006138411358617658) (lf 66524279119913) (lf 66524279119913)) (node (lf 876645) (lf 1004423676470984774) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 882806686598266936) (lf 17248821441) (lf 17248821441))) (node (node (lf 1946378251) (lf 7084360458003596869660) (lf 1946378251) (lf 1946378251)) (node (lf 1728707) (lf 8265123242996786741326) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 7231925392399170682888) (lf 8255283307) (lf 8255283307)) (lf 3326259)) (node (node (lf 1319069) (lf 837769590141796392) (lf 1319069) (lf 1319069)) (node (lf 12322920488879339913230) (lf 134153237331980) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389566517) (lf 1098986069003108364) (lf 8389566517) (lf 8389566517)) (lf 3473761))) (node (node (node (lf 11208351879) (lf 878307492667850806) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834773) (lf 9298023803242437673012) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961290) (lf 1098983324385181746) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105067245789) (lf 9002839861568947552294) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10134659219) (lf 7084360451406527102992) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 7896107289032050409536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 122609640243282) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 1044936275868319800) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 9297978754052024352796) (lf 15944730714125) (lf 15944730714125)) (node (lf 7896134315035445444742) (lf 860268901815189512) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927727) (lf 74774038937608) (lf 7449927727) (lf 7449927727)) (lf 3309885)) (node (node (lf 56628003282983) (lf 963875879145439272) (lf 56628003282983) (lf 56628003282983)) (node (lf 1843345) (lf 882810540257738772) (lf 1843345) (lf 1843345)) (node (lf 8121147507) (lf 828743699055067156) (lf 8121147507) (lf 8121147507)) (lf 3244397))) (node (node (node (lf 13490004101) (lf 1116998268757737507) (lf 13490004101) (lf 13490004101)) (node (lf 12416622741) (lf 8265123228703135580212) (lf 12416622741) (lf 12416622741)) (node (lf 68725987057755) (lf 107764957872188) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105591) (lf 1044936275599491114) (lf 2105591) (lf 2105591))) (node (node (lf 10537312389) (lf 7379562399781945344016) (lf 10537312389) (lf 10537312389)) (node (lf 68723570810909) (lf 9298122889031309770816) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 134155384815724) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 1044956066809086012) (lf 3391773) (lf 3391773))) (node (node (lf 120956816408724) (lf 7896107269240841109532) (lf 120956816408724) (lf 120956816408724)) (node (lf 13490512069) (lf 1044940126038065160) (lf 13490512069) (lf 13490512069)) (node (lf 16175194345) (lf 1044909887589253128) (lf 16175194345) (lf 16175194345)) (lf 3162439)) (node (node (lf 1333122667058085896) (lf 1080981565829988392) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8929206034056095482002) (lf 81371108990996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 801722104780570644) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 1974465) (lf 7379535394676855488558) (lf 1974465) (lf 1974465)) (node (lf 7852302357) (lf 105015708942378) (lf 7852302357) (lf 7852302357)) (node (lf 1153058410315186360) (lf 8560172037099036901396) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5301723147) (lf 1117012567442522202) (lf 5301723147) (lf 5301723147)) (node (lf 9076653869361651925142) (lf 9150485880549023481910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520860) (lf 990899676537126980) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034785) (lf 882803388063383602) (lf 8658034785) (lf 8658034785))) (node (node (lf 12416376969) (lf 864776894657396764) (lf 12416376969) (lf 12416376969)) (node (lf 11806492703664705568800) (lf 8265123239698251857992) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807751488355205487820872) (lf 9002677715489687502856) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309867) (lf 8560280150977884684358) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 900815587817930792) (lf 1237135) (lf 1237135)) (node (lf 15772246155) (lf 107764957872140) (lf 15772246155) (lf 15772246155)) (node (lf 16577880243) (lf 990893079265738764) (lf 16577880243) (lf 16577880243)) (lf 3227993))) (node (node (node (lf 1220741) (lf 136347495235619) (lf 1220741) (lf 1220741)) (node (lf 102816485367955) (lf 7084387492795500675124) (lf 102816485367955) (lf 102816485367955)) (node (lf 712777) (lf 105015306321970) (lf 712777) (lf 712777)) (node (lf 16846250203) (lf 9003056024455457079316) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971768328) (lf 819734300642836496) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12416639157) (lf 7600959380553625829434) (lf 12416639157) (lf 12416639157)) (node (lf 106994141370981130044981282) (lf 122608834936902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1098979471933276216) (lf 3195139) (lf 3195139))) (node (node (lf 6107389979) (lf 8264952078723155656732) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 8855446079352376918102) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 7453313342881852227592) (lf 16846250187) (lf 16846250187)) (lf 3359031)) (node (node (lf 1319057) (lf 1008906378532012072) (lf 1319057) (lf 1319057)) (node (lf 13893165199) (lf 105013292908564) (lf 13893165199) (lf 13893165199)) (node (lf 139104664576181) (lf 1044956066809085964) (lf 139104664576181) (lf 139104664576181)) (lf 3162467))) (node (node (node (lf 13356032135) (lf 878307492936286266) (lf 13356032135) (lf 13356032135)) (node (lf 64325524332597) (lf 8855337974269622157364) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 122607895019576) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754468946140) (lf 990883183661121574) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12013723795) (lf 8264952072126085890064) (lf 12013723795) (lf 12013723795)) (node (lf 137451705688242) (lf 9150485886046581620800) (lf 137451705688242) (lf 137451705688242)) (node (lf 7315693637) (lf 1044957723861254236) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 909834881834975292) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 8264979100320919928860) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646665) (lf 860285394489851912) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 8117450172732132589576) (lf 16040943791) (lf 16040943791)) (lf 3408193)) (node (node (lf 100617059360903) (lf 1135012667535654952) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 1004411578487455764) (lf 1728595) (lf 1728595)) (node (lf 7986896951) (lf 909808493555695636) (lf 7986896951) (lf 7986896951)) (lf 3285391))) (node (node (node (lf 2885787659) (lf 927851487487967304) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 9150593965840568942644) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 115455096930364) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 134148203708458) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 8265006115321614434320) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 9298140903429819285568) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 74770817318920) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 1099005860212703292) (lf 3359007) (lf 3359007))) (node (node (lf 516129) (lf 9150485866255372320796) (lf 516129) (lf 516129)) (node (lf 13490512009) (lf 1098983321566609416) (lf 13490512009) (lf 13490512009)) (node (lf 2105585) (lf 801722100888010764) (lf 2105585) (lf 2105585)) (lf 3293511)) (node (node (lf 10994736881380318601250) (lf 1080983764853276712) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 679957) (lf 105014500868134) (lf 679957) (lf 679957)) (node (lf 8121131113) (lf 7305739396888977145876) (lf 8121131113) (lf 8121131113)) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 1008913528579162128) (lf 1597587) (lf 1597587)) (node (lf 32439284441139) (lf 8265042160611307880494) (lf 32439284441139) (lf 32439284441139)) (node (lf 5839052823) (lf 122608700391466) (lf 5839052823) (lf 5839052823)) (node (lf 8389615723) (lf 8560181044298291658772) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956871) (lf 1135043458626453624) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558581) (lf 9150548930943806783542) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 1044957722250641476) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 8560172053591711318066) (lf 8657838145) (lf 8657838145))) (node (node (lf 12416458889) (lf 981870486713860124) (lf 12416458889) (lf 12416458889)) (node (lf 1597507) (lf 8855446071655795523656) (lf 1597507) (lf 1597507)) (node (lf 136904835915977) (lf 747672312182259720) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440943) (lf 1098989367538319434) (lf 3440943) (lf 3440943))) (node (node (lf 1826959) (lf 837768490630152232) (lf 1826959) (lf 1826959)) (node (lf 14832722117) (lf 111057050353676) (lf 14832722117) (lf 14832722117)) (node (lf 9224480056519836713138) (lf 7248248844) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473755))) (node (node (node (lf 1543577607) (lf 878307492130979886) (lf 1543577607) (lf 1543577607)) (node (lf 1089973376620331187) (lf 9150422829054728552500) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 794697) (lf 1004410480989077554) (lf 794697) (lf 794697)) (node (lf 70926889558125) (lf 1044926379994726438) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1543675923) (lf 963849490866176016) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 9298086856935755857978) (lf 12953526453) (lf 12953526453)) (node (lf 1876163) (lf 1004418179181199434) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 8117450199120411656248) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 6863008536317934354460) (lf 14698127515) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 9298167939321234718810) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314408036) (lf 828737105475076104) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522871)) (node (node (lf 319523) (lf 864793387331960872) (lf 319523) (lf 319523)) (node (lf 1843407) (lf 801722103908155412) (lf 1843407) (lf 1843407)) (node (lf 139104664461493) (lf 134148204101644) (lf 139104664461493) (lf 139104664461493)) (lf 3309923))) (node (node (node (lf 40134926016521) (lf 963877535526600768) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716799950966136882) (lf 8265069185507607035956) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003407855771) (lf 1004423675531460664) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 9002893904764476096550) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 6863008529720864587792) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 8265069192104676802624) (lf 35738222026781) (lf 35738222026781)) (node (lf 1908965) (lf 1099000919389798492) (lf 1908965) (lf 1908965)) (node (lf 3457297) (lf 107759387836476) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 7379562406379015110684) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047028807) (lf 882810539452432392) (lf 7047028807) (lf 7047028807)) (node (lf 1974385) (lf 8117459179931387346952) (lf 1974385) (lf 1974385)) (lf 3522881)) (node (node (lf 126455515504774) (lf 1080973869248479272) (lf 126455515504774) (lf 126455515504774)) (node (lf 63228026216531) (lf 945837291984273428) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130791) (lf 1098959680723828756) (lf 16712130791) (lf 16712130791)) (lf 3457393))) (node (node (node (lf 13624270987) (lf 1080973869248479267) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508503) (lf 9298276004821570879540) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369885) (lf 127556167467068) (lf 8389369885) (lf 8389369885)) (node (lf 2023663) (lf 107759387836458) (lf 2023663) (lf 2023663))) (node (node (lf 5838921751) (lf 8265042144118633463824) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 9150666030031676768320) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 1044909887320064008) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 8560181070686570725444) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 8265105201110486532124) (lf 188431) (lf 188431)) (node (lf 128106595131529) (lf 81370235961356) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852679219) (lf 81371108376588) (lf 7852679219) (lf 7852679219)) (lf 3162443)) (node (node (lf 25841409253391) (lf 1135030259721961512) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852417093) (lf 882810541465698342) (lf 7852417093) (lf 7852417093)) (node (lf 8121032761) (lf 9002839851673342902292) (lf 8121032761) (lf 8121032761)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p25633 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1410543bb894e0eea230c4a308c10e661968398852b0c0c14a429986060a6214dc30305350f9e19783e6a0a70c0416b42d586020b521f7c32f07dd0fa619783e886a70cac1a94433894a10ca218c4a5086110be252842e85270c0c149429786060a5a1aac32b06a90d461958350869b0cac1a6434f86560d3a1f6c32f07d910ae252842a885b129421644ad894212b2234c4a308d11196251846488c7128c23144678946119a821c32b208540f615e903ca0270cbc8094fcd89c63f327bcc4a51ef13e0e1818f82a0a317b45354dcb9e7e078427b83828413140410446f98df2060a6e3cdc71b96103472f504f89b6149426185c28e131fe438447398ff21ce2826c13d02cd412e0ed81dd2093003c25c81c8a08f06ec09450458096015c1c1504380ae14041aa5041814a0284010503f898a006c0ef503d8606178c0828296a0770fd4207840b1c250fae19783ea9b8f103c2058dc6a04b041c8125039834a0b7c81bc13102bd40d60d387b502be1bd63b086f4a06704dc31483d908a540c631882d6a05b110421c8ae89a23110421c89ec866b00d419a45538aaa154c2654cfd8606041414947f78ff21fda678d02d19fa056c0ae8cf099fb34440ab8cfca05f13dc292502d9a1233dc0ac8d4aa057386c1fb8f068ca719bc33b865287d716741f550298276059a813c6a30ca9409625285e9069210c2811cbf519a6100465543eb81be0faa72bc47508f62cf26e4c38307620d52228c13307b211426c4cdc91b12055c72b5021894206ec35284ac85b30c0416c501f830a063c090501d8a6601dc25b81f90f821c663a98718a03706340cd812082d706bc0c7816aa03303541f65017828a0b6a80ac04b03c1404e25184a507cd404627f84fb0d1108b60e1822ca01f0cbc06a83eaa01b18c416c500b8a6607047c6431d8d4e0c72804c32f07d5401e27480430a36401603390038f8e1b363d486cca00306dc0944fff820a0a627b3c4f703b91c6e17f81b906391b167b3871a89db024c102428189da160c14084b703aa1b143e042db86020b6a7fec3010c620b6a7fdc13d02d93fe634685a90c953fde7f58ff09feb134c28d4ff38ab2155c2654ff1838201dc0fd4fef87060ed41aa4fed9e760e0a7f5cf610da13fa633b866d0c2d3f9e347864a9fcb041c2174f5b864a14d47ad8fde9fc706140c781229fc30c042c7859305ad3f7e0e0807d03f51dae3d4876a9fbb06140c781289fb7139401d81c89fb3138c2e14fd78ae615bc34446eb8ea61baa79fc5011e7d3f56072815e8e270bfc35781bd06391c0e35386568dbf06ac34d84990a9a0bf404982c90f561ebc40687e10dee1c6c40586df0fbe3f4c10280b3016a159c2b484eb008201dc0128533099e07ec38b87130f521fc435f87bb0e06003425b81d501f2175c0c1866b025a186c16d4fd38a9a0bf404982029fa31a4c1894fcf89321a6c2554fcd84e604aa0fbc1c10afe0b2c1158f4d03ed1cae26a872a9f9701f40fc47278ffa1c9a7e4c26f025700dc0e44127824e061c0954fc781be0fba141c2fb05053f16014833300c63f0e36487649f370bdc7cd4fc180520cca7dfc32b00a202a41aa420980ae08240ef4fbd850e3cfa7ddc2f70d363e747d08fb98eaa3ede406871a9f6b20143774fb383723ec608381289f33174c7cc4faf8d3612642a583af1f5b15a47d5cf670f113ea6316862b09953e9e17f831c9f4b136c30685249f4715342b44fa18a9a07341024f9f893206b47cd84ab0eba1ec63d987b09f3b0bec1528f9b835a0c5a7ccc2fb039a1534102817f05093e5e08281b9057604a27cac629026e0b3a0b8c59d01be09020b7c16f030a05c27c6c4b71f1a15123ffc4ef008a0d02364c7ff0d913e4e02180668c3318c434446158c3219bc30a4f918c8615127c7c4b71f1b1f2c3fe87b69f1714c42a04f898a6615027c3c1af02493e1619985451eff1d9c3e7c7f10f9d1c3e7bf870e9f0717b408882969f0302ec039477f8efe3dfe3fe87629efb005c00880729ef7046408981a09ef317b4088842e8c131dfc3fe86d08c07180c30486889eef18bc2324f7589ee0a36146854780a607822a1c547095e150a7b9c11b022a06827b8c5310a893dbe70782711be5033e06880cf03413db621485ee8cb7129c2ad83ba8cb31964336865a9e7309b479c4f6b877a246a383c105056e0482362c6c50e0d1dde3d487769ea73d4c3874f698cd615a44058f67901a1f627b2c7fd0efd1dbe27181c88d6b1ad43b74f638ede1ff43e14f618ffa1c3a7afc01d01e939ee08381a08e831b143a047c58a6614c473d46b98d721f12395c6450a891af635e872a8ee31ae43b84f5d86520cd27adc38b1eb31b0438b4f578a8a3d563bf8f538ffa1f2a7a8c68f0ad11c063ff87009e9f15d4293478581a603d2360c6c10f091bfe3fe86fe9e9b1ca47a5c7f10e253d26275851a9e8f035407a40b7816e3d163d78f438fc21b7a086c10b021e0082084c10d021200827a0c1030202008279fc05703c10c5617b8314937709942e5c0d3048117162e584bd0b8926c64d882ad053e0aac4dd49b193622a4415089d493630a8c15789b09e7b0fc42028ebc9e770d4c1de83549e73034c79bc59304813cd60c3818f02d93cce0d7810502513cc60c4819102d93cbe06980210992090a715c3f3080a38aa796c1ad0625) (q (ReplayFast.packedGroup 6 0x236c0d5893b1fa208345268847212e0b8451f81af1ff5211e1068a4d13560c1449d88db0356211c235880320660a7415282e1146a28fc0d78105027a0b540b380d321b20b6c820867b03413f4653d88db141a086c34d81ab03663f444d590e3a1a24152870c5e50d11437e2a883aca1bb18d416c90d78b2e1a2282cd0590745435636086f6a14f00b404650778c720b6a7e8c46b08de3f440b644858c5e121432b4f9985da429a0b0c2e702c129c60b884689277236c49d89ab14e20f341e38f9914f62964526851300be1abc0de90770d1e29fc84dc48f095929c649d8a7714e20f2421f8a5894e3236c4d58a7721ae29fc4238a7b0d364354526821b21360b7c51f8ffd030a063c0c8814902820514538847110060a741528a3521b200840eb829921b719fc10550d9806600dc09050d594f6236c4d5847b0d36068c25590d121a9435e0d1869121a61ebc7a1909114f617648688a4d21ab083450650d388fa1a4425550d18f5e1f7c7a187ab1f6e024c2a690cf9f4613b40f480b49f330f3453d81a30d3a3e6484982df05da28fc53f90cd8c621a9424786568bb30bb42ec509b91b629dc0d1909aa197188c1684e7b894a39ea326c693062a1934864c7d70ead42ee07780e900413e663ad87df0eba1e4437083bf21763e62863c62f027e4262862c1ad2065430e7db86daa183065c09050bf837612b2796c09b075d17660d2847d2065153e31d846882c3188c09882f908fa1a440d384990f561eb43a18fb50fae0b44167815f02c219343258f2d00ee14cc2bf80c10a821f2c7b087270dfa07e411685d90a9e1f0285ec105052d421e2a59086a1770f1c1df8a5914c6152c85cc095075e0d8c2b450b7862a423405950b58dea2022831c16120c602ca848c3c9212142ce09b8454a16306240cb8122a15f07bc0f981cb053a0a944098a34a15b13dc855c04b03bd42a627b81de8efb1bd43be50a78d260c52852c13f08cd428e2a583aca143017c05a509f8a020d4a84ec13308ee188422a509b88f640ca84cc38f08cd425e23c9032a0ef068c1df907714c61b842a587e30ad115ae33f84308acb15ac32f8564a12b0694849c69d0629424652c805f016a02541e08a62a0eb0f2c1e1907514b1423e04a8315016a4236370875ca1171a7c18a508980660722819c69f2065421e04a83aca10b1f7c2b450838ebe1f92840c6b30ec541fe0198ffea0fb3f2c039507b8266188483cc3d908a541de05a8095077e298a83aca6320e7144c838c54b0ad141be255906d8f621f8a835c7890db541a62a88204a0cf13dc80a5065816a3e7c2b450639e861bc2830c62108a5417e0cb8128a0bb1f5c3d6505ba0aa3d1405a5033862a40ae3ae87b10955407638c86faa00f00dc7ffc4df03913f4609f8a709f97011c02481a09f8b1afc37b40b7816e41527e0c1830fd13e7e37187e49f3b0d142184f9994c63e4604a80b49f0b1d243da4f5b81be16741214f3b801e006407a4f2d8c96135432646df86021b7a6e4c32d1b91205e0e0901c902b0c847c2481386063ffa140c1bf050120461b1900683ef09440fb480f86423f12406c2a91f31202e81d902a88a3126c228480589aa3e42401c2f71f3d1ff624d90328ff301f47ad44ed85fa13b216bc30505ad1fc617b8fd08fc30c847e047b38a6a3f2a3d4c69f1f3908a60e18228862f0bdc18b420385fa080a0fdc1c103f507e60e081f889571264255433b86460cea1a0c32306810a1617d828483ab06fc0ea420585fa08121c5c325071508be0e1822e8457070c11547a185ee3cb2189c2f706250c4617b8310861f0bdc187476186563cea199c32106650cf6191833c867f0c8c19f434386460d0a22ac49b08a90eb624f83ac889f126c22746e78ec21b9a3afc7610ebd1d263b087488e7f1d8439f47258ec21c92371c7610dc5060e3d98182819b1ecc06646f38f661bca3c8c7b30f211d4e3d987a08dc31ecc370400d8ea600323a8c7530ea11b663a986d88d9f1d4c367472f8ea61cba35fc7a90d7d1b5e3d486d68fbf1f843ef478f8fc21e3a390c7e10e411c2e3f0870a8f7f1fe43df47358ff21cd23bdc7f90ef51eee40287ba8d87201436147d7900a200a3cec8050f391d1640287448e67201439947c1901a1f02372c80d0dc91e6e406879a8f1320343c44743901a1d0a39bc80d0e6d1e9e3eb87a68f331f5c3cc474d8fae1d323c1c7f10f051b4e3f886d28dfb1ff437e46b38ffa1aca335c8130cd51fb640b866a8fd7203c33547e9902a19aa3f3c8110cd51f06405866a8b171fb42c547bf8fd2162a3dec7eb0b151eee3f3858a896f1ef425b47b98f7612da3dbc7b9096d1bf63db84b68df71f0425b46f78f7e12da0c1c6fb03051b9e37e81828dcb1bdc0c140cd8dce0332361c6e501990036361800c8d7f1afc00646bb8d76003235bc6b700191ace359800c8ddf069c24c84ab0f5a2014377813102be200c311864b0f5620343a18253059d41661d88398859f0be416742d185f20b42229c49b08a50eae24f83aa875f127c1d74389864a0e221c6c32507190e1e19283869c5710347155031860240c219ac32906693dde2518f76863b0bfc18e4fe5894a3f92806c301201940661979018a0af0afc38d4fbd8a023ef282ac1ab1f9d3e6e34f8f9a9fbf14d47ef4fc78b3a3f1a7cac2f91f291ffe19187fe8417) (ReplayFast.packedGroup 6 0x46242a18c170c8a45ec6174c4f860a2e0c18181dd09ce078c89e8b6509a60ccc3b286b90a2e146482591710ec63d8462a81eb189e2dc45a6915716b931565c183050606077425c917106661d8c7b0918b231a463c7e48c3318aa455c631518f97da2f248ab8bbca31b2df47e48b8ea31707045c183050606076c01e917106661db436c8321231603040068077171e45ec20b8baea3172e2c61b815722b146263b686cf03d6019a8c3c591201146161658c1aa307164426551818eee1bda8bfc535203a3f7a627c29d0332062c2fc9179189d45ae0f5802922d545b6014916ca2fb1c3c1994b6586b60da45b25177a2ee326c26b8ce0a2f70c0c1828271209545e61398120a2ef44f40cc818b06060c1426984d1194e412c7e68271024145d606586b2a2e7115c1f3514d86060bfc8a6517186020c0c18281db0032091426181dca2bb0c041818ca722ba30ea8b7c077011145b6199916b8eda1b3c03351698a661bf28b1d1631705459e26885f7102145963b886b683c70c0c182850100ae078a8b1c303060a3d9a8b0c8db02bd457e36b808c867713a419d4c0f809a0d4a605c07d0a6a0e325ffc07901190cd6270837d06692ff62c885c097f70c041818bf981be167412240038002000c0fd8f4d045d2fde3ec8568976b1c943f64b83a2be2ed45c18bff0cfa0c0433a818b0326302c5fe816717ee055c8b1916117f609c41318c0f0caa2fe432282cb12b9458e5fe8c0b17fe19f4180867505fe25441658bf904d6303c32a864512d545865fe8bff0cfa0c0433a9163054a245416582e117f24584493516397fa2ffc33e83010cea0c0c49f82cb05c22fe44a7916184d619528afcbff0cfa0c0433a830305fe09cc1378269181e2fec5fc8bfd181619545fb864505962a1c4e482a5156945762c9823ea2b70b7c520515980ee02328abc2cb22ab14cc7f85153925e24b4170893ca2a317dc0ba514f86c613a402183409feb0d6c2748ff4a29b4524163514b86fe137419a51478aea086a8a2c59120312ffe8a28bfe981306640c5812297ff3f6c5ff9147181e302420b8bb49813303c18182ff006e072426f8c09229205d416385f917f5452633a86830c1d451e33a83030d060bfc8a08bf9228a303c129824d176a2fec7e482c709be183a8a2c19903163f3427181c90066048a8a1c0330edd45061808303047e08f425e913f8026072289ec303060a44ee02581daa27315342b3513785d61fc289ac2f90c461f02899d13314860b8451c513385ca0bac55450b78d3a06a485b51319262296c1738a38a1af166c86b512f8376041c256866f086143a628290e90705437e04d90dea25b041c091512b829218ec232409f8d56184a04ec09d013e008209cc6ab224101b609d813900da01a40105129a11a0c5a893c1310c460b3a892c5eb0535448e348846f095544860da84ac908f06ac423511f8bb603fc142511d821200841198296a237152c2b351198ba60a1288bd1171d9e17ec79551178bee17fc76951158a1e2812838c51120e1444e0888432a22304e40b340d981ba03640d0510f870214aa886c301027a0682885c13d05b543be07f90eea2131d143ab508b835a422a859c6292165431e24490c6a20f04f480651058b26171a49dc13308ea3f52296c7c1127514ae29584b90a59438e34781ab08f2438a867c54d01261bb43788fb71e861f7c867510383461a6c23d90e2a1a702540d190d31e8b3d1405951018082075287fc1a721a543f686886dea0bb11e482e50fb8f1e1eba879c0ff21e543e6069823ca1ef0444218505d9fce417482a50f5820e10c2879c49d05f2176c10f873f85061cfc3f64a25812a024c51250f1865e0cb423150ef8bb60a0a876c395028e119a875c0ff0bb63f02874c05b016941ae83580b4a1cf1bcc3a350dd8e8a1c727e2c04109d63f12377c47d0ddd43560838f9ca19704cc2295099875e0eb427490d5071941d609a82ce9f97022436c876c9f5f1ae43b24a7f8602437253dc0311f96008253bc62f213129ae0828124890f04fc243816c94c712ec26385c694b3136c2e34a4d835e05b251ac79d0f5928368468f9a93570aec38948db8de61d72423c09501651f9627185c68673012c0104175908e0f4442383cf02e9084e09888da82ef04e409d802082eb29dc53d87e502ea05dc0d68a4d108e0f0c531854b0796296434d8213141a26ac28990751f5e1f6419c8fb714d63e841028107146a072c15d8a7e8fcb1f9453b48db85ce432a3f2c8470786298c3f2809b041e28323f2ca7b108e236c52683c314c6152c1e58a590d36083c4d58a0d1f76144c83a8a351f5e1f643f283391f6e1d7c5358205062e04442f681cb053a0a6246dc84701761a6c10989ab141a41d417e87d91f6e3e847cb8a34908f211c1e688daa15f04fc0b6493b8fb2159a46dc93b108e06d424888db0d1612b246dc847127612440da88db215e06a452690e58d5e12b2857c8db108e0efc531809514f6152c1e38a5913564246289805f20c9414609e8ffc908f236c4238211141a024c4d58217149a29dc0d583c90782424452c8a630dba1b6c7a1805f0aa21c247db87890eb613b41d78f9b0f52079c19c8a3520a242ba53fc5ed0531211e4238a7f127628fe24a8a3ea1b319bc33b8656a12f15147e8c6d90fa928fe0b78fcd0cb1211e53b8a7b0d36))) (q (q (ReplayFast.packedGroup 6 0x128425191ab01331db43b386d90f9e02342a2814d0131001e59884cf1922469464a83251f9a32ac2be8c73183e19148054005804600b40128005192203b45b34005805a2dd42988007000a2cc426791710742469464a8fcd195615f47c6864518e503b6272832922e21a1433d819f0ce612840ca86810946465c7e681c904d219542cf80830a72125c26580ed0672140a5bad1b116ea00b47ed8ca496eb319c5ba8c0d198a46c403c832523661d8c3b686d9006e32dc05e80d30d66070c62651b3a36200dc0e48fdb099a46ac6524cb781ea05340464c67a3622cc40cd8673031a1a0465b804b023a3e9c30b8c67053226c42ff8174996f00c48b88ccf017601cc1be83f31949303625284a70086010465b9043181946c6139867b0ce612842518655235f03c424b516b86d245aa8d6c279180546ae598919d86ca0cca5edd18f17b646741d08bd3005a2cc4269835b06662fc403c87670f9e128425191ab029a125c31e8f70a3572f4c0168b3109a60d6c8d4c3330eda1b64046519da31e46748c78bdb17ae2cc4250818d032a128c269802d16a60ccc5f891a90c7a059c24b51a98ece1f3c2698f7096a71294253835706d20d3c0268b52a33b0e845e9518fa31e46745f2840717e9469e4bb8471164146768c7919d22e20fc42038cd2a34b129425384eb09d2300c8218c8ca347130c1a651a1a2e2325265dc4a5094e304c8218cbaa33f034c121519da31e4672659cb6d09ca32ca8ceccdf22e20fd4665519b87fe332a8ccc4a5094e13ac2748c07980e410c657518f9f9a45745f283f117c133a63248bcc99af0b2c7ef4ccd8b26034c136824299670df47ae4b358d761e0c1c54b31966a0e846598ccd166233a41fd8cd6996745c40cd84a5031a128c1f49013002612f47ae837d02452cc68c784e11662066c0c6841b1966465c091803906de3d728cbc4a5094e01341b9834ea32b164c12140998c7a125a04bc09701321aca8c9c4a509462e728c8c67b0ce6195a8bdc18d032a05b264fc1a717d745ec2554b3196620e8459acc9f166a46445f54b35a2e2464a598ccd7094212940c6819509462cd4598847502da25fa59accd70cf619cc23c8657094a128c2368b34a3270fcc6665191882e1004674918fa2ba33328c6c69d0a9606a48c5d085062d462634d905522f741b42b451778d3a0c42842d0850eb544de0d6869f0c4211bc1759137219343243255171894a128c8905163882e10045d98ba122bb1644809512181aa0fa25cec32f1f8d2e165ce90431709124e35284932241450631d814905b5427e02b909ea27b1aa430b46198d461862889cfaf0a312a0e03c8a829e9b08bc7a691548b0b16142c482cea20b13d41a851018c5e11827ddc4c303c13ee603c80889eaf06bc0b3438b80f20e2a66ac4e906c6010c19f438b8a620e2a668c28703c132c63188654993713ac8804c9389d20d8c28d4c89850e090262ac1070859313e1ac8332988b16fc32a4c378bda444a613c0790a623d5c1c54c23828a0b525fdc26d22092fce7cc86e50ea9002e005822e97bb14cc2a247fb8ebe1fea561cac3158e11c44ae4b838d320c5a5bec4bb098e17025a6cb4d16be2fec5be8c9308062f3a5bec41707fe2f725a6cb4f16be2fec5a68bf3080233425a7c30106062d3a5b2c26322812d7e180830304d243e25a7c59304d608fa5a6c21d22ba09ac6534ab78a6615141738fde9507112c1c6422586b60cca10cc3631f25078e2998c2a8007458c5c1821900062e9c89e802516dd000e5c1913d04322a0c2728003004e00945be8fc9171e07ac5c7822522c619f433a86831f9a19545d78611172219142fc8a048007086454184e5066208940118b83169a00ac5a791710392078c7e68b57048e14cc5bb857f16ba0b2c001422584322e0c89e822495072a0c0148025172d2a0e5af802d169908965d4802516e108665b2821903c7306c180830517060c0c0ee8c19170e45c460a81c303c6308419191631856139c33e86750316064c61684cf07420e6c613865702da308c0ae86490a6225744a782251f1908665c1913d03c608646278a8316be0d8c6444a8397060d5c182830303ba12e40ed800f1eb9285e8ab88e98e2e1ea636b9158843307045c183050606077427381db007a45c40f18c4f188a157c10c83cd07920f0461b87a90596320463a8b91099e14cc19180770a82326c3e547a986020c0c18282ff11d227045548a83142e2ae455b855109da3ee43d44c378cfa19d40c58193186d31165c191710cfa19d40c58193060a0bfc10d80ad07960f0c1e78c55196230de61d8b8b186e312c1d0865702da31140ae864912f132c60e0830517060c0c0ee84e703b600f40f182cb190231d45c884cf0a660c8c03b916f0da2326e35982270df931561808303060a0bfc4e08aa91506285c55c8abb156e026c7dd4c4fa2c6326c5d38b8322e2458c6248ce118fe455c38b86d7074245640ae8cd496cb458c5c181e3066244f45b28cb116de0d748bb87e122e21d8c6158c4919c231fc5d38f6122ad2d965c1913d03c60c0c18282ff09a62d94199876d0db2076c0ee803d0972313c2af821b015a45ec8b78b4d231231528bdc4d306661db436c8b8716aa3064047918902ae305c7e48bb6989f2e0c182830303b600f426981e3227a2d9419987670f9e313c5aa8c2d1832) (ReplayFast.packedGroup 6 0x479611891e505b10d0e0228342a427484c17582ed1145484e45982e911b948461da90f4a41f0b944a9520d85c62aca905c2e3155148264b28aaf05ce2bf255fc2df157d481e1708952a40b13e41aa51f3a3e6292c55882e312cd480e34b869915f148062388af4a3ff47fc1b2836b1a8547fe76e83671a9947f61778b02a3f713e41a6455d897215728f5c24f1d293a3e580896705ce2ac2399ceb71be6094c747425d84ba1ccc3ab5197a3aa465a4aec2dd05d20bac4ae51e9a3d210e48f54fef9fde13e41c151f9887626022aec4bb0ab947de17482eb132547d617482dd12b547ce8f9893905be28f28f9c2e905ba25628f8c2e905d6264278bcf1706ba3c228f7c00f002202aa8f6c05106a1402e338867f21ea402c25651eb886e2b5a8f4caed08862b3a805c4f92015479e43a885d10be209c42b868d0b4e127c2e891daa3cb063c14b51e38266060a85ac62108ee04cc85a51e185d224ea815c4f10a4d402e815900a846b0adc11a51df8986131c2ae50b582be42d47fc47478e8e0b3a8e1c47f23853f5609882e31fa9477633c86710ca9476e89a862305ce200432551d9893a41ec310879d0fd5475e2788524a3ab0cbc195842aa3a70cbc2ce84ca846b08d485e46298c5204dc2295197821a10c2805d197069a0d4489680192016058c07a51d1827e0fb28e7c13f02d147362d3864aa397069c45451c98912119a8dcc431237210aa8e3cb290b56296a8e2c6210266470e32590b502bd47062d78174a14b13942718f12891b123485251bf803a006405551bd82220a6a81ad035095546ee34b8a00a373042c1f646c98d921ada815c00f06a11e8634f902b0f411fd63eb87f4a36f3d847f8434389de0d0a8dac14902820fb28d9c11105313c666b78f0f06ba3c623f8c1a505da1fc28d8c79d0ead3c067808d6306b2356a780c36706c23c02622c6790ce23112377c6910ddd2a3e1548a8ea357274c15389b8a34b3d6c14d519d80ae077a8cdce171f7638da047c7050eee1ffa045c36306d23c02000c08f0002022a7e1c0291f8546661bc804d22093f0e0328fc30fc106c60d88166a32f01341a8519181b60902889d113066530960608c24a2ff0c948bf481589ae20528c7c07701314626016919c989f00b462746ef85ca1bba65fc1ab197d186618086189ee3135c7b85033835640ca83dc47520f5114623a84509f430bf47d04f4584de3d1264dc1e91935449e17391269f3306947cc4487836a121a53bc48914ed45a60dd8fb08f6707043d947a18d3e1e8282bc6a720ad001e2698006a1ef01dc29981f8a1cb033c07a50b98bda43da80dc4f109e61a2280ac5d30505404e25590fb075d402e343867f094a043c2188fc780a206827ddc411082e38ba7d7c2b903b93d167e68fc909be4532677d0d7048533a651380931219333e16e82df126d33162a580950eba1d6c37087910fbe42e405a4cbf81263d1482a48038d3e200a65dc0950a960eba65bc1bd21c93296350860e9923152c8c44c67858604925edc3f7081e10345ed8caa989b06ac8914c258afe08b260fd0c513f9304e1338240981b012c602c0bb006601ca5f8c2bb02492f6e8ae8c9497af164c2e14bad9702067a5c6c4e317192e065d683f71776038425284a317ae2f6c20b90231702304a5edc4a50946300c64a8b8187d2404c0098019098612f45c081c897af066c252868109462f5c6018c95065e3f1c1f49013052e00647dd4bd781c2066c25286810946105c8118c13065e3f1c809901b052e130c80a4bbb87ee2eb48ae840d19292ece1ce8082975b0e845d6915d0812103c66f4bad88120fdc6654b958caa125a5b3c50516ce067a5c6c27103912d9e20783f716cd2e261389142850f0a1c120801919a12e161238fda97030adc0f04b7584e23f6a5b3ccbb22ba2d9a1fdc4e909d62dd41fd8cba96eb1414207819e87f713a4275850522ba2d9c1fb800507f52d9e25284a7180a410c6564ac389c609ac844464381c2067a1fdc4a5094e2e120cfc19f000a0fec5c040b7835602da1fdcfcd176645c45d083a107fe2e6a1fcc1c1099e45a20cfc67b0ce6195c002819f174a2eb43248b94833f067c00280370cf612840c6819509462e9416d8b8902da2e5456182cb171a0e7e069826904860ce625e81c8833f00145c0409982ba0232002c00516620fec1fc83391776133c1cf8bd3005a067c04c833286732cc41fd83f9000a2eec5f283390a66133c016819f19d220521fcc3fb000a0e741fc40998a6601dc016809887f30e6c3218c29183e45c41fc8c2496a73ebc199464387362cc48b8864316a63f346554b5396620e6c8b8864316ea14cc2678321005a2d4c5b3857917ae0fe46694bd789c609cc8c885c896eb2cc427584e91f9a32ea5b3c02d064214cc0e087b91f1a1b4c23f915896a7070401b8b310946129c8cc8cdf09c609cc8c885c90af2131c3dc83990da600745a946438c8610448cd46438a6607042678c95234a326419386430afa3e321fdc3fb00092d4e8ac814d01e90fee5f89171199e2d4c1cf8cdb1f9a0fec6774b5397e232948b88ccf1f9a0ffc677433987362f4a0cfcb5306b62f5a076c76d0db245ba04cc4a109460262003c3690fc100168c78bdb16ea45c41d080071f9a001465f83ff199100168c78bdb16ea14c403c91710742001c0028b31099e)) (q (ReplayFast.packedGroup 6 0x236e2dd88da87f72db40cf83fb19324a8c2008c4719bd2e960e080770d652db61fd8c9918be41fc5b68029254e301c26f832118522e9466d81c100ee135c3f087630d664a840958be498bf0fec64c92a319be09cc8ae8be50802332a623d15d19950fee01d83fb16621ade1bd8ffa8afb00ec7fd43fb807632cc5d28505033e00ac9508cdb099e0fec1cd8cc30a6201e419284a50946129c6038c5f195e2d9c1b781bf069a0d3c35b800d0986006438086fb07de326c2be8ccb04ee337c2c48c4704d6090262fcba50a0a067c0158cdb1fb614140cf84cf18be07a45c04c5fa2ce204466f85ff04e2317a951c41707fe4a8c5f24fcb9f961f82603c4a5094e01040218c06a54f0d5c25284a706d20d74598929d195d4a961e58526a54745c466552a181860304950457d8afe15f4950cc472326332a0bdc2a3043e188c2d4817b0e62097a0bdc7370e8605ea865c47521954a7e2f0842aa53b13d41a6528d8b223f92876c48921d9051e0a3928ca537041c94cc1af02454a5e63d8c7108262f2a94ac1490c760b62949c2c50e352026404875f06294a4623f90389f3b17847ce47fb8ff61802947c2c504354a360a18020a5170b0c09348db8d420b0c309431391b60c4a2a7c1490a9d18de319863709954a2601c8f5ca50f00b41c4877f06654a1635492838bc2183a1c4c49f09360e221c3c49f093614c41c3433b893e127419d438980f20e22940c0d5004149fe021833c80f73d8403d81fb026a1aca116c589045949f624a865888b7116c1f683e92003179487a406980d2400293dc531071949e60128064a2d701048b552778a9611ec64f50df8136437a93ad089097242aa3d0c1ad0f4149ce019804b00e549c618185e30d1139f602b92709cf3148428e84ca9a4f39e473e83631a4d49c62808350a4df17a4218526da1ae08fa8e3d1c1238d21368e0889f0b5621328e0c5a7238149ae2cc85950d1149a62f286890b3210ca933c4f703c124ee10f893a8feb1fd47fc458d8b1e1634344526589c61722850c1a9214141a604d9068a4c73ed43ab830ea4c3177c2ee84caa25306a4894409f820a06ec2f1903d057a0494666809ea4bf0b0c295525d857a204a894d1290169496628f9258a4b718bc3158677194a16e48dc83491f5149662918fa88d8b144434a80931f461b147d0525786ee4692929c5e108610f961f28468a48b1534049909089bb13747ae51a3869a47ec27e86889e5f16ac797519fa266494a86dcfe302d13fee2728f5c9e6b1aac2564f3181de03a41829041034204ec85d4f2f82ea16bc50248438a1e26a20dac3cf092232dc0da4493a1b60a6a243c191041506d69228305092206d4256866f0ce205bc07480ef090e475487a90411cf604ec85d80570415121e2489245077e0f1c0b7925701e206d425686ab0cde124c7fd848702da3cd4798884302763f7416380ef01e23cbc0eb90ba9e5f0a6c797919f2346016292bc1b5092249142568671078e05bc0778f3100e6012c105524589220f3465b83cf043548c6028834e908717148ea9231110a44cc421924510f549560d48314a4a72b6416e8abca4a306a434e8cc5062949162d784731de548a634a9228a1bf154486f92450409493e23983d91e412ed624f82fd0aa22ed4102524d820a0482925c59107cd424e2a59092a34b01340394111822242e47bc8fed234949260dc831ca48f148428e8fa8a48b1e44391437989ea0de42934c9f8d36327a921c2e1122913e619584f8a46b245c4eb82e7137d26461708990a413484490452218d361a44580520393ea27fc23b8920923f11ec48f51b3886e27c2036c1b701e201b40b3518989a64622627c4d7189d467634a92029e5b154479642358bce08d2246c62f09193fbe2f691b29fdb14048ce4e2da4423fb2589d2211fdd2c3e5878b21086a2c4a54bd235152e0aa41588a88952f2a5c1528ad689f313e426540ed81da0cca587c441161d07c60f887090eb1202e405903b081a0fcc7165241810211740a54f239e46100471b5239a47248fe15282b1154148f607881b0a0df25cc16f8ab889f713ec0ee45678d3641bc2b3523b82ae285a91ac9cb13c20a9c4d941b19fc606c2278c4f109be149a731c9cb1006277268ccd2b03ce3462679ccff03ce33ca68fce631ade079c68f4e6383d6079473151d789be475a724ce4903d23aca849d235212548e657d82a9151948de4e889b7054e27f267dccfb06b633fa91ad083244948ce1fb84091e41247e236891e9b8707a46e15231888610dc4484b0f88722c3a5f5c69b17d548be4f0844113b935a67a081288b3b0fcc2058d6881bf167406f50978a6601dc84b8088a45b19e43388656a10b1a748429094a45703641f452298a1e15a2913c69d062d489634e8566a0db41b42b24db186ba36c2911c5bb0c21488619583290705484690882e105da255a908cac705be26327c2c621026611dc2294c458cf219c432a8c450b6e3fca109d0ff1f0a084a8c8d19105c20bb44ad519193260b7c56550e78cfe48427cac2db2322414a49dc2e31f2a439c49d521f914e23f290ec0e504c140560c7819701063d020bdd01502f60b3a90dc8fd05de233a90cc745224d075602281d4a42b0bac90a48a7914e22a417388e6a42f0b8c172896aa16b0bbc85a48a785c20bb4453521585ca2ac206fc0df07d9) (ReplayFast.packedGroup 6 0x219c00d883f0d22126487882fd10da1f042e685d08f1f109443383cb0deb10fc42d45d1886a475442f44259ace03de78a886701ee068c3c740f78f3e1094439868d21e221b400d883f05fa174478a886710ae1fac3a29127043a1fb409886f5065a0cbc37380f7256e217c07f884f10ba218424184610cee40fc14d485d803620fc17e842510e6174434690f110da3c5443388570fda1e7c09886f50dce217495b82c9029a18f423b91e690bb3c541df886690af127c1df885c8f3f1e7c21288730d1a21b400d883f05fa1744197832d10ae153c8ec8860a56f03dc95c50f1865a0cbc31192b69e2b109478a887290db006c41f854d0aa221b41e0885c9e2b10f43cfc44b10bd1bd600d883f0126026c40c83c310b910962128867065e10d4870885e884b0f3443692b110be1bd443084250f1f0f3c40c46f5890643c40c28f34884b11dc31081330936068c00d883f0126153434782fd06560cb4197907b07b247643cf879d0dea1be4390878f05ce10947e98cbb0ff23c5200dc20f0035419634a80950a96144483252bb851e07822b3c1ab0acd0c760dc82bb06394ae6195832f0859440615f8712a1d306147d3503b897e00540e4401b841a006a626c38307a930de196832f2201058687f86ef02c120be23f847910591bd6194832f0f461e6c37a880102be3f9c070903a8ba30cac19785d30ba2213c61b885e902f4ab4430401b8422006a2bdc0e50b5e470a00dc01b105d112e195832f18a90c7e0dd8f3480374ad442e886d0a96206404a801b10ea1a3c18f8c4d10ce4ae484883c710b50c7e40c805f10b60f1c40c805f10b6006c43a886d256a217404a81fd06520cac43381ab063e2184891846f0f5e32447a190e8863f0ca419683a3065e0cb42a788570c4606ac347854b093e0c7c235848b0956159c64888270f561eb429e850921a60b9c10991350fae205c2bd8fe680370cb4197801b257a218200dc01b10da206495a885d06520cac225805f10b60f1c43383830a0a11b4648444b90da4ad442e8095257e219c22590a30f261b8c05a92b98346359e0da8826889721b425f84c5065e123c1e3885b0a4e144c6b5844b1acd006e4368819256a217404a801b002a016c03992bb10ea4ae495fd2bf10c206ac05a8f430f5e11b482a52bf865a0cbc95ec62f0912118295dc05b10da4ad495d885ca56b156c95a52bb989a4ae61e38866a56f215c310854f10c1313604a81ab016a3d0c3d79055189a43fc2358861255a209a95ac32b065a02a41dd52b3823a1852958c32f21c14abe197843f088610dc44d90e111194ab609f90f09dfb0d8c77e52ab86520cb41d1465b8152196a954c2bd14d544360d7910ca2b70bb44a8495d92a225748ad51cf835e473a917d22f087e110c4fe4c67820e319a901c62f07d9247e48f9202a30716f430a4e8f828a020a564c08107310d2619583492306430a4c8c9d5138e0b8450249599d1e26444ac82ed1591264616f89909eef12247bb410b8216430a953c67f0ce2185a951c5b30b72132a950d2a11c02102c70752a1881a103c77040a1860a028404081a0956b0bbc55a49f1888210d44f846a78d4e32c2949cebd25030fd4762525d9c36101c70a524d881a102c71c51e389c609cc2e444b389fa17841aa422f896608ba8dece17081e3c428b3d167081646f4138840d1bf546f62068e36a2cf09bc1399166a30b00bc199516788163b42889c4d309d6444a8a9c8bb054e22da005c2cb001607ea044c02d00ee022436886d91ec21db40fc84af0665438608390c38bc210ba51ac133146942de0d38471095541b62d38ed094570aa4515506b820a151a7fdc5ed237923a647491549eab06e49264f5380860c9c35a86b307c2453a7a6c4df1f913cbe26788109b6b311c10d4cdfa4d60fb266dc5750a55332e1d883509987115c1f64cb3848e3cba657c235056e40f413a8ca789c617021d6c095034a0bdc24f9227231a1d748f183ac9943178c92e43ad8eb61f7c3ae87910dc21a740d4911b0a96025426783ad016614c404285451eaa49ea64cc47b100531be04f8c5f846240f262cc5451ea63f7a623c6ad252528d60d384711f9e28d42294951a2a6257490b8950813301e404c4c3b89be091c0e44c29894a438260dd0d70489301e10381de885310a41aa4bcf80624a025cbc095216d2d9604a906b197511562558a3508a92d2e33182ce950318c43814a158972130c2e44929a0da41520bdc2e502f51a1631786568b0f0734049854d09da430c05a45838cf21a14338901b1f490c2e2f18616845b169c4d640cb819608b2184c4d709a6136479542f587e6102c6da422b898212ec2924229a1723fb47f742018bc60a5a064c17702cd03165a68c3b12522d2c001830105ea0c0c17f8b6518b209e45cb8a1518de328460d8a810492455c184830b040207fc38a86bd045208ac06480c50b0e160c7e04b65969a30ec7a28bcf01822d941238271194e15fc5a68c3b142a328460d8f4d172d2d967a28bcf169a30ec180818b032628546378167172e093c4cac157125924a64ca892916ca30ea494c99518de3d145e783010316064c1828a1512522e5a4cac995169a30ec50ad18518dd265662c830106060c1417f8a11142a0a944ca4be58056055c046492982ce055c494426586020c0c132823c96db00c487281631ef5)))) (q (q (q (ReplayFast.packedGroup 6 0xadc53542818c460a02776c1af031e059a22ac133034e1152774c1ab20b50cfe8c0833e9d9718bc32a408f811e0752413c4f7104d3b2689f91949d33009c0334015802a4a8a622c01518892f3e00a8bce8c6f005431b4147802a051a064c015019105de00a81769d07005492c4e79802a496a70ac015248d384e00a92609b6b00547984d6b802a39e26b4c0151ad101b600a806c9abf005480a409d802a02726abc015223932c600a90ba995f00547f94a7b802a29ea2a9c0150aa5316600a8fa8821300540844c37802a3d02086c0150219008600a80208997005426542838eb21d5439c874305052fce2d784790c95203e26b880e90b7064c42d485585da215240fc407103d213e183884e8b071a1c2c14b4b812a428244bc1bb112d10a627e8428967f18bc8e4495d85763d52034c10300d10f960a183e4913f1a7c910426581a6099244ec0152081226e0d39034913311dc8e24897a1ce402a44ac1c122fd224e16e9216912306948f0488f988e05d2242c6a509092236362817491170a9440148898f9e1aea168c75b062d07d616781f505a1221e082829a910b14d462c4883879e0f3410d487d805a4562140c1310af506ce0d990ae83eb07d41404879820e494a43bc095225112460d4869d092121b60d49226897f0ac428884be90cf06a484948598a96489242ac47710bd0a0e5a5828290a70afc7d348518aae082a426c2c5057e1712422c6770cde43a416c4841835a20d62a584be905f19fc338860e905b177c2814035806a01ca188c69321920c42415c0150c6a18e473c481f88160fd478143f1880e10141f88f06903711d423f847b167d1b261738a4e8993069c0d281a311ed12fe34e918a895b12b46a183631db912b61ae835b1a991246662922688c3123c18f444d8d42488a0c3c1871f4d112e1b48e8288670bdc0998bf2883f152c914432f8d4632c2196c6c900cd0ca6247902084db19fc21941399ec6324a07bcd571abe0d6c6b5401f85ce40da00dc2d520a606143368fa6802b112c136844d063e0cb400a841f11390056196826d089a0c7c00d882d01ee007c1948015065e30dc44a83d908ea3c0c09c840b01ea16ec790441f84da113418f832d003620b407b832f105e107c43383f31dd1113607b881b078e0cb422680f6865b10d407bc01b105609b426484bf065a0cbc248888d196e06ec25680f71e6a1a2c33686a5034a224423088930b82222c176847f0b4e48cc8e24491803620ac1368329065e11ec09c84911e06102c7e68f208923006c415847b027209b419483f307ea3f34786413984da0ca41978832803709b4194832f255a124409c881f11162234236801b106738ac70a83f71e05006e248826d0272207c44692ad111611b400d8853106603c442282a1106a0b1440180f6906b09b4194832f10533b241f98ebe803720cc0d78ca1255240fc078801b108a0aac401481f903e03c481d481f84da04e49568329065e10d4715889507b2384c2048f028923124440f843504da132425f8329065e10e4405889b2042170240fc43504da4ab426484bf065e03c42e384391136225c810889f109a493a248c491036a223240ec3f11c25206e21b843911051e8e17690c48deb4a4c20583f31d9513160d781670657063c092426d84da0cac21a844b09231104448432b897e00540e48c4701ee09b419580f104d240f421a92b1106620ac42982a519310cae62380f7256209b42358329065e0cac40585bb1126431417682e11056216420ec1af20990cae21a826d865610744ae841d087210dc13683c7110509b60a6841d086e123c1e387a3110a107c136441d8896124440e882a86570cac225888c8657131444e843911364abc43e8329065e0f241e583bd1132207c444868f012a1bd4405832b083a36d237ac4c9097e17248f1826b195e4a2c623885500b603dc41a82a52251131621c889b097e005424a84c50b760722262c6a1003e0ca400a832f101603d432a867711b5113621c889a883f0bb437a441d897e131420e92a5103d107600d869d05ee4ad4444881b0a0a1274196832f015a06a48c6809507aa15a414e83810fc61f643c88cbb21463f7420e841f1ed21b9430d844d08d2225240dc54b0a9a222495a884086570ca419592b307051e8e10e8437093a123c2488483110a20a4436907b087204cc3d18883207a21441e783bf05f603fc40d8877034602543734829886e20a240ec3cd078e21e4447848f079e0efc449881d110e1a3c0d180950a9642444194d679dda0fcc770487b835e21ea4aec491086e0f1c414487b81e24132436c43710f509b600f8329002a0cbc436895d1db23a5c70083f501ea09b4770495d803e0054197886d07e6102c74c8e071dda09b407a48758c6221ce35085bb0ca921b6194832f07ee103476c486786520cac1978ed908363b52430d16124a9217e31086930c952176884912690b70654344477f8efe0e2a42bc13d05a9213e8ad895c907f0f1c24b48278702149a40cc4d70fc1205e26b85411efe1f823cfc6770cda184a3c7c105057a411a37acc4701ed075627781d48ba319dc32a40f78ba2219c21f80f70796216a2e8c3cf01ef006c10d80f710ea4aac247886707921bd2212c093035602ca07bc5d1084a219c07b882708d611bc40b45d1884a219c348878f103206ac25587ab084a) (ReplayFast.packedGroup 6 0x2f34090487390e617fc2fd8ef6990f321c76e835f1da9321e1ac83651dc5022e78c808b1ab60d6c6b1444b9a4e321c2258d28990f0d6c1ae8d2a895b12b46438ed490e73adc2fb8eb2889b21cc33b844c995b13fc95d4cab8d42195264ac6770cda184211bc237004132362758e52990f3b8c1b48d4498f316342654c73823e045c0d04c6d82ee068262ecff722dd0e5e1cb808298af30dc7c3408181020682629c14708c9310e0418020987f091c12046d58e9a1b5261cc10d085930d634186750c253096040807f0e5914a6301824089e7204c65084f30a51306e2b7902a8a6f14dc1cc445f88be216a0f8c1f1062d119e31b84669807051c1ca808297eb0b14356861292e311f42378970828b05140a0c14100412f860c490c097b70c0c08281a097a7450406f4bcd81d603cc44e41878462061a352c6a521350c4e23f8312951f46ac1588a8e978b06ec0838124977722741054bad8762410a029c053009e06825d0c4d11e912e7667e8fef07d52e6e1298c24972b02542a590909703178430b4b7b86ee10c24cec9b1133a05d415389a0800b0014798417f800a05fa5b6c00524d9028600280a096d3001466f4b67800a44325b1c00518352cc60028b6c965b00149154b2b800a49a253fc00519dd29ee0028db494d30014935458d800a163252ec0052345236e002907c91ab00149384845800a4392396c0051ef51a26002901a8cf700147eb4619800a1862301c00521ad036600280d8894f001453d44a5800a29fa250c0050c050ffe0028f72819f001406743fb800a1a220d0c00503410c4e34691cc833f069416f83132071066e0d282e924c622420b5c1af02d604920c6c0051e620d42061c6ab250500161fd800503360d640c6841b000a0cc4061915d033d030e0618381000a0cc41ff84a1094a129c5f0819f161e21147a044a7800a0cc45ed44a38aea443a0cdc3fb0186129c8cc80050662067c1f9867a831b066c1ff84a5094e29740c684a5094e128459584411659066e0cd84a28d030ac457444a3800a0d6425084a5161e030c1c083fb800a0cc40cf83f317b64574808419b800a0d6406183ff094212940c68a5314ce01c446a872d079229a20c6cb6707f6066c250818d0d02128c46d82c3092e03c40924005a192001254ec4c3097a149a396c0c300b62d9c3964005800a067a396c0951dd1032e27786fc800b43245cd915d2192325406183ff033612842528681094e2eec5e980052332136c646841b16622fec08e80cb052e30fc62e872d20ce1ddc601903704f210fc54e4b31a192457464a84a701864664646841b07fe1284252884514ce2cc421f8f4096630e04061484596ce0fec25084a30b7646ba33dd15d195919ce220843914cd149625e8524833f2f6c0cf8cab17ea0fcc8b88cd2833f2f6c20583f523422f4a061c0c303360634094419585624642061d0410ce6030c33d819f166241041ff818d032a09c45ba8bad02ce2e6c639884516c5030e33d819f018610045b4915d082e2dea061cb6707f60e7433d819f166241041ff818d032a1004061827122ba2eb45d0816718f221160f481571221030e33d8b31108a067c01783211702458c20b81bf1992030c0038079210119ee5ce8271208219ce0c6819502ce2d9c1fd867b0ce612842518b94973b137c8208b6707f619ec33984a1031a065425181c9001e004c0b382db173a18345ca4b9d973a2f068548211205d2e760c6819502ce2d9c1fd867b0ce612842518b9503361a048ca829b058e085c29286438986171a1ffc64307fe2e748ae919318a52e763218247173a310c5e08fdb187d2f065e290410c8610045e04b9d8cf6065416d83ff048e3f6c5e290412046091c2718ec887ff128c2528bc520822f345ce83fe979b190c61c825b17810ffe1ff825b080631e21ffc247178a41047ed8bd307fe2f825e2d0af048e2f346368c5704b62f14803819e979b066c0c68125215e190c61a867b032a0b6c6664643a15e2f34128824f0c86321c7e68bc48c872fd485d8642990f067c0cd818d1e9a439a5e6d0af033606345e680e104a6315c64390e79712048a864cb6707420fea85dcf4d18d92f368578c57179a3d340cf49f193e227f2857d0bb1f9a42bc1258249179942be12390af09be072400990bb0cf6065416d91951f9a30e412a8bc0a177091c85790bb04b2095c8038bcca17742bc123900717ea095464350af975a067c12a8259190e067c1258255048e072c14e8c390d02066c14c867b032a164c16d823ea14300c407a5093a08a0782065cc5d03361a0414b8c3f20ce46b4065505b89ee149a820cf4d0c8540fe26090aaa077469c58d503788361ffa81ac50f0a26249215ac2b512f12d9e33d8b670ce611ac32b5015a2d6001a808c00517412d9e5b384a10946206c808846d08e62632808c4a30942206c4c484791309030e25284a3017a030c1f48cd296cf11ac8bd48458082010c5b342b5a40e257a0c3c2b5108a479414b866d030d16f62de85b5099504e68a781eb02712f5e26d860d17ad402e0b8854e9fe704b430d82d89f8f1a6c2b44fa981263ba27b1c0e521693d5661b81228b93136c2e44f4194a610d452a4f3180aa3f1a141c5230a3e132a0bfca7b02d105f60be817f05053c560d7901f02cd3c1e0e5901109ee2eb2053c0a700413c0e0eb849294d7)) (q (ReplayFast.packedGroup 6 0x417c0dd8bdb152e47a454f844323652a7e15282b1086e2a7a4ecd0271b8627848b4843913b1370e9199221081a37ec6e18d06a44b489410b8211079208a2912c5750abe049c91083c9245d4886813923308163f349129221102e3502901c4ed03ca02d2813d0271d820dac699502786ca0d9c69e490998b2409a483c909120e10e44865191a46a48ba8bfd209088243c2340d20322fe34ca114d22f246a08a4587910d086e1a0459c4909888210d448446738ce605d2878d19121e115ae1d08cb689f3041c614856b0cfe4a3427c4d5386d6354a921cfd9070548fe08390b924de07824d9c9e113660a8e15189a2a0bf062482f5153a2a6231a91aca97087e110c91f8afa872f00841cb84caa45348a46fa840f1d8941de34484ca80ab0a5402a82929b17156c054820a9b0741dc2654cf39b0633cc0f581e51b1548ce8408ec0a45700a40178d06a453102c2068dfe8a8f42e42a352259cde348c0f48e3a9b07366467a81e91b05488e06b824489bb0dec01c84dca4433b4c2058ec2a42f3eac65d520da0860e0a2a3cf3f0a8e494a903d09f09ff3de479f842b085a13fc2a3513d8bc244f2901c36706b234d28fec5e32279043e11481db1fda0774087926ea3cf13d429351e581ae090a895d12b02e24a52565c2e305de2b2a8bdcccf12b245ec28890f09067055c41951cda44e0c5c8ce8b429313206c23c8988947728ec1708a78a1e343c455982e7160538ae8e68ad905de257a419c02b142d20767158833081220728f0c6e11f211c2e3858ceea3ab2b5c2888ad4a39b0bac1748978a3932c042378af2a33f2abc1728afca26744cc8cf8a5aa33711b423c8b1ca2f7333c4ac851123213a3e7478020957f0bb455f4da787ea369a76cc40b07ea3b62878d19112d11c3e3879188a0e7051c2344e1f8cfe387a06bc0d722f515562aa850286171aac1854fbb8bc6183a341c6830cea1842793d0731f7514de327862f0a6e0e8a22fc45f21e126c606d80d7136208fa421c1751086268c2888a56908714544214f09a3363c9c7844d2980663ffc84484e30c29115e8ef858c87d3115c1f44c5d8a6631724dac8d51a5115ae2b589b49d8f472476083591d8d47261af83651d7141ce28a907315fd3eee83989d29e4f466c7dd84131e4d4716355860ea35f40244054d578bc6355a2f5c5eb215546b626084bb0a4d16f62de8e52a35711ec23c8978a347191484b51a18cee19b43074525898614928c9c2ed155143ae0c58166a06b40d44c78515124541ce289850f13a93c2678884151e113db634988769eb31ecc7ac8c0a88ab11c422a428185ca0a025f9c69117e510ce0d284329cf318ac9014a7b835e29ea609c4fd1ed92f5e34e9072968b3a0c73c439f806e0e7a11cc635047118ce34a8b448853164c609426784ce2f5a02ac05508510f9631983e49e0f072c7834fcb893a43aa430c1a310c10d261a492529ea700a47e54433893610ca2bdc2ef0af5205e2998816896b12d47a9407b838201ea838c69520e1116e06e845a822317b408850db835e436a385c4050e1533be677925c9d6f0adc409470b88163ada168c70b05a1462e8c5919305d60bb449b5199a3fa25a28c9ca4905de25928c5c98d15fa0ba453c5181a01e11a28bfc3611d7145ee06d81a0847308e482951719232278c17689ca928325a41548940a2d703ac0925163820e43d434189b4999f45ac8b1495792ae333c52482e3155d333e66782e91475255e4b28ccf12ad45ae91a82ed05be27228b1c9272486245a8b0c9b713fe269c4fe817b1385457617582e91319456e4d389ff05de248255ad20d02e928de21f844115ad1b263648a369127224c55a47a18f420ad4176913f85be2af2798c5531e61385670a9026a23b28740e68a90a21b12a421f8b0ea21324c452182ed14b543c606c8b68a1d3250c1768a88a1cf21e40839199025130a661483fa80a7014c0ef50e58b1a296286bc2ab056205d2864c1e920d1430607980eb004142ee0e581dd1e0f000c78350af9dba426e6a181e91ca1420672581e91a6541f64f189dd08fa2462820c18f0106042281cc3eb10152ed604d8bb496a7134c5a98516a04708c46a2501b88f611e449350118b1a1702595ca9f054a2bb24dacb2b24de132a153c9b5054e27324d8c301034126764d8899c802b005432a4ff7924a244c1538916931311b44c44fd980aa041c1aa4e3d83d238f2407c043101d3f5e25c84c30b813e9661b8021019e049214fc9cb053e26ca7bdc6a90c1e1a0c354860f250a3dea7c3cef91dbe105c7064e599cb2353c0f48ef49ef719dc52e4a2b9ff639f485c499d933a05d41588a2a8bcf179c14b4f738bce42f27a4c197031204927a0c42707f53cc629c84ca8c7318e431a82829e331a247d24ec99386188c4ff4b458d2e1a345a24eb799de38ca729c67f0ce2184a70fc6770a72179a70bc6ad1701384656c8a430b522b5a6dac58d1fb136c600283529a23007405549f19a2227c26b1c05303b5349e0c48bcd0e0d33ee6938cfb06d236c26a2c2b7217934a678381e09a4f368c6d5836319f130a661485e9099504e62fc81389a2703648044d0d932611e44c54cef881a103c2048f0c99bf337c70b8d1306ba387a66fccdf06d20d6c6864cdf9a160d8c70845e78bd6179c26546058c0a182c1fd4cd38c0626ea664c189032e) (ReplayFast.packedGroup 6 0x39442143e99ff644941aa408b81760f2c04583d124be0afc16181b7038a09c4131826f1eaa44b4091801d1846357c950844b07d2202a225c6591e11022e0db808b017222ca045c3cf0115096651c820f99f60ba44a9408b836e048c08290b1042a0b1c89683cb07a2022c54e860d1a26202a045c1b70246040c89683cb07a23f8c0808215020a083c6b182c70b360f0c1a782d5053a02b490f860b171a115c008802324ca14dc31e8657011611ac1ce8e6310b6112c72c8259102a426a42dd01b10b5487e8d08cab0d924a82905c3f51aa93d561378f549327264c49251fb84f226ba8fcc03704d22112824c34f20920d328d6c07924f541be81a891912ee14444ba4f09a2f63c2280dc80320dd18ce4cc89b7138627f44ff89fb124215342e986330b4e406a771c4e12511190e25c86429d3f11ec44d425384a63bda71ec3091c7a3c4426a8f0e9c7b133c2688f1299bf337c70c4cfba416257a66fc25b1e2531760939007025612e490f4b0d93ba2c345904ac987a20f2c1e183a3235a2b22407d09f0416362c8fd44ad9c7a3492225c4ad101d022e22584ad011631748fc82c90596135c26782431d3d203e77a8edd1a9a203c7714c5d99f6337c015844b19f6317404551f9811633ec84b844aa3ab387c6a2503f99fa40fc2f351a78bfe2042599cf2723a92c3628a8511163d166e2cd8ff688e30414091443b8876111421e8b0c887710ec8d3847123f110ee58d843b166548069008968961b25bc2388b0ca46f268486289a6a46b3b8474b82531c01232e47188cb039a231a0b6c1af02d9402e3108af08a53402c2944e439b8a094c72151db84a2096c6e04d8599ee07a46c24efb86420c8c77d501b88fe476a4a6d01b129a27fa919c06b1ea946d633791b4a397472c524414185aa308c0a04bcd9fc63d5a0cbc189032e2f34092522f8d56185a8c0c19105b543f61c0812692ff110421c897e80db01b491e4d578572355a053c4a9014d2e063558b8083eb198c0fa50638d3643f23d0c3070f413fae31b91809f97068c831433f86460cfa5a0c2fb1f9500563508014931348e491b4985931226124c9c9f908e227f211bc2371316264c2378986967b0b4c0ae815b1af1172e03b91591fd607e211bc23708fa11c45a042d39be63ac40ac8d92847b034c2e582d304790fbe59e8296847f10c41f740db848208fc06d8ffca44f01bc0358020a39706ac46747338356472a125c24b0e6548964398174a43f490c0944fbf85620aa447048ed9abe04a2459c0371089229e90f88a711da0b7c459495192a205d27bfcfbf2086082a32dcf7f168513ee79f865b09f523ae47588faa443035461c4cd1802632242618cd0a4373ba457d500b860208f2565d00b047d166e11e859b05b50b96565899305ca256a11bc237168d3b6650289fd08fa2492686cd0d08f611fc5a3416d82da436a6b3c3e71015344676c8d6698873cec4228d1101e92a4e5348c42950f2a1c54982df129d483e1239132947328e452182df12610b7616e8914a327403c89084c308cd44c620984111edd216e4af920b14850a6e1db838285130a24145829b10b60682820d1312082483c4bc504185de0b8c55e42b5856a41048c982c905ce0ad2906cad5164e0bb44ba5199866e32ea4a8d1f72331224e59482ef12ed0f161e2920c8d931b244a8884f112513ee7f681db09f6013c1dd46c9909e1b244a84f6783b63d9c82240a78c661a4434d8b488147028c053495385ba254a8dac6710a05221e44382c69673110c21b8b38a36703141b3836516dd467e51686c5134544fe80b812287cb0f9411e501782ca058c0d04f419ff63e847bc4c43a03211647a0908286230b841884ac5958a2bec16f898a868f0d1c1db83b118853c36786901685a7166c885429b83420b4c8f2410982120a6a6dbc1571b6d44566c5821aa2132eec10d508394d2403a40fd11514050fc61f8881ea08344fc56c4bf997f2086a2ccc5991e43467c17582dd158d15962b292269e1b10142038ee0985343847bc82c6947719bc61445999476292206fd14101be166240fc81f1e1a0fcc79050179de6102c76d4599a0a60b542cc91b49f4714447d14985931a11cc4c2423984720b546578486985319dc33f8c2882db05b409d8cb09fef26ec120810102453e8606f91411eb5286606e92408acb420c2b249c9943227240e68a86936326c41204bf99b163cfc32d4bd397a62fe27bfcaa1144e33a47d048eb91d60b7c45842318462408c33b90529a3334642a04e73933e244416f89a09c7f46ac591847f12e538ae31b8468845b32cc11681749b073f34765494192823fda4a6c47f124125064a082b1054a253212cc5330a6239ca125c24b04b209346f1424b9c1e092c74e418d800a06840c680a3004112962528d82991b13a46464d219ae2079c6904b7796ba2ddc3228b709bc3484c90d88a89b8738ac8844d199efe0cca59ec19720812a7e68c81eb03ca38fa46ac6030b1a09d21e9c25104b6378211bc477167908a680b823720a5043e087857507a6084446a8217153e072c0018fdd20be370c114410f8aea0f4c1088fed1d8e23540878a9f0396000c7ee905f161e370e0dd8bdb1ac5235635492a71fd2235485d4a9f87a615d41c189d984223fb21e9c57507a618547e6812687a7085c2ba855f244a0f4c4ec91691fba))) (q (q (ReplayFast.packedGroup 6 0x343bc914f0baa3f7c31385fd1769146e8658c0a8447088c2d2825e843307a410c451986c613a424f8fb70f8241a40f4851b0d2a1462465c627044e41d2415c48b02dd20661808185032204f4459476584d200dc66684e30f0a0b645fd470180024a3a2cbc1af205206bc7ab9111244e3f8a16cc41d0eca1c0408a80ef01d204f45b3889d0b2e441c16c863523c646822cbc2bd058a047407881af00023fdc79c85970c1e1aa410d47658e0204545b380ef01d2227416283010002181c10d882b0cf51c060788701047b04f411e82d48e0303bc074813d035e32847998bdb113a42b47f4910a88073c1478984031c31180e0348e188513180c1444633828e0fb2148c5331f1e3e22040c0d701023a3c8f2408181ae0a4404080208a5715d4294c4df20b51136004803d03f207f40ef442b80020fb41f3901900e644b204ec6770cde3c1c04e428b8cde0a2c2944379889a16ec70a42b99fd24a9c4da42b3947610aa151c4f703be003c26f8fff1f5e40ba112c10f0a5500d61be803484030ae410040899b223a741bc8d31011202b4159907f1d5600cc7ed90891d5a3a8c266802d1ace0a8a0eac33303331b4c3b3408985660de4698907f1d5600cc0cc8e9503aa079c7ed8e471d4649d402581fd1f0239a41ab808883ab0acc1bc8d3120fe3aac0198fdb21123a8c266802d0c663e040ea804d0eca0894752463385663f6c751802d06f234c47569089099a3a741ab82a39ad60cca0eac6b90e020acc7ed8ea320fe3aac01981991d2a3e04025804d1c8e3a941ad81d505463fd21bcce69004a3a7475686331d46135c3698767000e0ccc75584df0aea0de2319cfdb0567066474a8ead056634c440c86331d463a741bd83a11d561854754865903d617fc3248a049033232c319c6331d4a36441598d31004a3ab426b835d0fc21d9c6ff8e9c8e83137c8f34633856634c40cc8e950c66391c3a088191d564054465c57d1d4520660e387410eff13d47a74741856634c40cc8e950c66391c1b783751d4640547554633856634c46c88ead0332015c79f85011f060d541d2909f06ae2eb41b78ea71d461dfc40c437986ae0d7429384f51d490ace05d83791d56066474a87410bfe185408980f11d3a0acc019805b1d5a364462881c71cd2369c389801b041a492481f913b1a1a391c0f388cb0c6628047d4899a9b4f133c10d81fd21ee3d843e58bdd0c7a45ec11c804b02810de66c88ead1d3a0acc26f83791d4a452c75184d7005a313c6b5cdff0ecd1d060cc82748567066413a81c70aea066410b855f1d5a364475584cf042239a47c487cb0faa3d843a091550c2a3a740cc82471d2a03c4089903f128244ec16f85ff1c8e44741594a6b837229aa0ccc1991a6235ac6d38fdb06ce3a8a6d3cd6b1be23ab46d38f4d1d56133c0cc8d3100521f843b38e9d1b2237fe3698e689b4f369c74e4df19fb63a8a6d3cdf11d5a36440ab8da71d46135c26e80771cd1369e7ed8d6b84de35ac75183a11be210247544d9b86ae15f26b5c26f1ad5066675681991d4604746b5c40d1be1359e1ab835b234a3a920ccc1991d56133c74e8fdb04de37c46c88e690056055c564864907423aa20ccce9d20fe3d346c88df10056055c73491590db21f540cc84d71acd06667c4855f0331076e0ed82b724e9359e8a58ea28da701dc7a586d30f9e455404682e717b9358629985311d0933ee67d8d7106ca357267dc36706d63c42665cccb05de0bb44d04ccb92220bac48b4c799eb63fea634c02f005a36021e9c3d323d637fa630c3b10705174633785d0986b064c8754c238ca2193c2c69076967346e46b34b2d8c86138c63c4b0f8cb2195c32184e318b12b268ac8fd117b929666b591a0947340241f84289851226c2143c4bd09720a1a4a9c0bb128f00cc8d2485da45e460c7094829826641e23f7c7ef0d3646ea3f7c9fb0d2a27f2394c37522091af67418caa8b6314cc0fd45959b5e19146cd44dd805a46a225bc85d1f31109e79e88288797135439486bd0e4e1f3c25b87ef0a7e141c2d8428f89ea0dd466541dd961e10fc59c41b7892a05ba0ccc38124bd01ce009801900e502ae02380aa81730d9c1ac8d60813b0a3c0ee408b85ea022c6d740718a262d22036cd511dc20da477b406982ae36b2030c42709fa16542f7400180023f3404e400180da02741e8800100e2047461a852b033215f4062400180d2027407780f11ffe01a404e80f100da000c18182ff229a45244ce8b5b18c207a4036800316b60104034814d015a2e3c01280610d961b4c000409d80da064c7ab806880db02ec04e806900da02e40d8d007024d02e604e81b7017201a40d881a1024644fc09f84dd15910ce62928a58836301a408a8eec813b02ec1e5809d1f9a06c204ec069036203bc07881b7017202747998fb10c2a08544ce86f50672403a04ec06901de03a40db8115013a068409f8fc9097a40641f8485b888605d204ec09d202d06c60d880688cc704048b545eb8cc6180229bc2930bd642f2034c0bb00d10666205830305fe31a46728365152d01a60db8069033204a47a28c0880d302ec034408b85ea369a034c3cb011601a40db8537024e03cc0948fb120be3f346b48d5f18060e7459683f08a6f022c82f81b71166049a22bc947054a258a045c08b07970f2c2be42599b86403412c444ba0de) (ReplayFast.packedGroup 6 0xdec04cd24d1c310196138826f0166102c031c06504de09c4677839d00c501961cd806384de018c03282710166098c123840b1bca002c6e9406384e209bc05980650c8a13541238063047e002c15185311a0635d401285450fa61b5c04c83a11bb10a8e123827104de02cc03280630016375a11fc27104de02cc031857f038600ec03284d504c6091c04e914b047e35f47128dd71c3a14cc8ab832309d2407211fc57f0386191426a83250a62002c7c6823f09d23752031c26f04c601946bb8de904e202cc26a86450a6215143e986d705461f2c7b08c27064a091c14e8dcd110a43dc0fe8551013608fc1608dc103b63fb46828de7004a13a403183f885830194164826f04c635dc13880b309aa19142a287cb1ec243dc3ea8751048e0e840b786591bd605741798927060e073415b8a868547452c682802501320e846f5400b8c8a13542998bdd0f963d84393800a847f37b47128ddb044f0b2c442400b8afe002a032c26f00ca09c4950406580ca032e1be857c813b01341b98f8080cb09bc6bd82710166098c6f1857f038613546e885330c4e380403280ad0c8214cc7b090f703fa0274705866b1b8a13ac37e83250736381204ec37b0aea0b0466d406584de189c7008d7b1ba201dc2998d09004a09c405982631bc615fc0e184d500ca382c34b8f6121ee07f404e8dc50196380c1b8857c81970c8c065409d9ec213941378bc904c6378c27b8f75089a089c1518fed013a42a470385730ade19ec00c8a690c6e08fa34bc5330c831f2c402864080cb366c012857f038613540328dc50cd61b448b7466b9ec243dc0fe8fed1c060c8c27483f880cb14cc012804109d607a403286c70dfa0c8c418836f1c0519061d08e088c4f09bc1388331254117f67db8737101917d62a682048bd719742f541e1898608d40f0414f8ca6329205fcc590cad02be03b84d7064214cc0a8814f004a20542c087e11ea61a3c3b180af1ec243dc2a685690fc6060c05f803f1749117e1318f5a864f064c22f426584ca334a113c327044d173e26b8f8a88eb11d4414428b8cfe0a2a01ac0bb0069013e0278c0683b7012c0ed45a5864a3bea2d1c1ad00021cca2c5c1ab20c516167cd91cc8b03135c68c445f830a117a2a7c017180506ce24581b28a6b0bec34685d30cd5146e01c8f468a331a543478b28896b332c4eb89ad05d2249a169cb3d05a6365c0ab8df886a310bc21684fd06a112c68c18f5c87c302d47cf8fc685830b0410d419983321a5c34c8ad283332c8434f8ad6816702cc70d81991a2e0d9c71c84d71bbe36041f08e0e884307a48b643e589ae45b21efc3f900f618747e043db9eca125c224927a80130da42698008861b0dec2be40b38166066468b40b39c723604059805b024d02ce012829d1fb602cc7b78ddf22ae1c5c36b839b1c520e8404c8e3280133f0c0048f5283330c3471b8e39099e383c6ef8d8103320f7c1ed83e198d207520cccd811bbe383c1868e371c72133c1be83771c36388c6348199189d0f7e0198f81009a388c1868e3706b60f6e2be8e1a861b0c348a58e1a861b15d48878381153a02ec039830d06c70e044a9430d866221e48d742cd82e22b2c2a783e4852b010c8b2914e82d306440c48168849b427c6c59231101d089e0e191748447410c14a42198972077a0fcc81905a905ce2e886c882a71aa430941359c3e42f2071ceaf1d2e093477040cd8002086a059cfdb16ea098c044406384460d8c02184b10a6a01f4274849f05f2189c1138135061a02cc06681f90e2e1c5438887770d9a1d3435c914f01f617543de87e90c8217d428b869d05e6038c361806303461be2066c0cd04320f6a066c73d0d8e1ad437f914f21de326c1ed40b384460c3409a82270c4e0d8c02184b101663d8435a87b3229e03ec2ea80cd02a61b3c3e4840f0872162c64987252191054e74c81e920d21c7c20787be8167088c1868135044e189c17c8363008612c429a807d09d2127c363874b0f8602cc0fc87170eee453c07d85d5019a060c0a980630352103c21c82f30f76145c34787ea81671b4436387530dc2088c186836300860b340b980fb00c6453c059877301321e0c3148c0a859b1e543a586c7026a089c31382f906c6010c24f8183059a3e4c03181e909da06ac0d4872505e6168c2c585cf0baa111a186c1350c4e0be41b18043096201f4274849f096a031c1f085810d8e1d2c3e1914f0ef21c643d9821907b6060c1668bb5061a0bcc346868f0a2d0f6e3919068859b0be424f851a84470d8c02184b100fa13a40e083230d7e003435987170f8e1de43638fdf0f66453c17c86270baa14643988219176a41a4392822305960b3428b85f507b6162a166c32300fa070402186bf0e2e3f7c16582cd0f6641a4391871f001a1de48a785d50c4e2ed435986c70f0e1d3c1b185350d1e1a741ef83db0b4a1efa1efc7530c4e0be4021849f05e60f7c210851b8306068c03143dfa1960e32111c32300fa070402186bf0e2e1ecc25890690e3a1d143918753001a1de48a785d51fbe189c5da87870f8e0d8c27485fd0a2e158c11181310b0a146a111c32300fa070402186bf0f8e12c464981eb0e2e3f7c1118323038201f402186b3001a1de48a784190dd21e1c2bc853501ce0f7c775900f1c190f7e8a783df071917f6191807d0382010c35f87170f66)) (q (ReplayFast.packedGroup 6 0xbc7ed4015802a008c20e802f002a01a40a88ea080d304ac76f8e7f0596008c0a680151c3203046d680770056039c3748f610e4e08bc0fd4023802a386473f8edf005e008c095815b1d420b2c034892c82b7008c00a802f02a33d6c201807d805e01f2095c0151c323b7c017824f19be3a8403ecb8d00264652011c015005e008c78990a522862e347f0801300fa0af42e18fe31ff901f62148150804700542d080df080500560118f0f005e04ac7e684b9097642940ad816500fa005482986770cda183c8a840159dbe3c3c2fb81752342005462386c882cb056c017812b214a12e47e68e7f1dbe03140118f0f04563a8442b82cb133e098c0b2811d022a44fc6ad804f0829098e76f8f0b0cb2191c520422b805e04ac25e8e7f00463c3c14389bb1cba09dc6d6822b023a356a0adc02f0256429425e8edf00463c3c1288ea1073e0a1c4dd8e5d00fa41440ad422b829a009464d87a90e09056e08e82bd1ab607a4659407d805e034c01b80f480cb01041b585f724f2400c0324023805e3f6c138815b1e9a08ac0b780231e163b7c789865919be191c49e4023805e3f6c1388e7f1e9a08ac0b78edf1b5a031483f8d5b04c6056c7ff8023001e137c3068bc104ce397475080410182093c4128ba500f908ae138802f1fb603141158271005e3f6c789840f04c509c60178f4d20fe3024138860d0672183416042719e9a4932133c02f1ffe004c14584df04e246541338001245a2a047fe86190322116a131c02f1e9a35fc7ed815b1ffe008c00984df20fe0bc40598ddd00ee383413184af08263fc48af8716845715d4115441385920b2c8ca8dee85e300bc83f8f4d1fb638640ad84df09b23774131cd7f1c3201dc2ba826309b9056e0178fdb1e9a056c5f68e191afe38340ae8e310aea4934115c4df005e1834115415b805e3f6c7a6815b0b423e1c20b860282b71b34017815b1e9a41fc60484df0c1a0b44115d04f0b0608ac61142d1805e18347a6907f18120b062b7857321c909c6145859304ce194432783fb0aa63c62131c3570a4e13d478041519fc60b5204bc4df0efd01960f48ba0805f0194207802e80fb1ba4073406d8a6201e43958fd117c900be160806504c609c4168802f1dc236bc0ab806c805f0194209806509f6009c1318271011200bc6dd8f290d7e1be4779402f848e09c403284f704c602240e180c109f60b4471e802f06ae46143b687631eca3d84190802700fa320c77c8c851b420e74773807907161acc93d86cf012e00fc021813302a21b9c3c98f2d21ee39da03ec24704e2019427b82630112030427d82d11c7a00bc1ab91850ec63d841ce82f11b7e36cc03e8d8c85e30d5c8c2876d004e055c36742d184e20b4403283a108123ca2168c06504e20b442a283a105e1151613882d100ca36840ac83a11de50b4603282710a8a0e8416845458a8a019427d802704c609c404483a10dfd1516204806489f709c4017835709ee0b040328d511ae613ec6ae83a1081235b227dcd71099e46143b686d9082635b41ce8d010d86359403c90a6882b07a472e43cb8afa3b7203ec2cb00fa16c2137c36903d2444a0adc26f02b6055c6dc426f9b3e0564778402f89ee0b04032826304e215f471e826f005e151433d86d50796055c76d8e971dbe3b8476e839d038603042bf8ed7064a01e42988fc51ca213ec3c386fb071613a41d2841489f703040e1872f001a2e6c02182771e7e3b521e5c57d04de00bc6d480650afa00bc13884f71c7a098c123839d1b5e36b46d58d8f1b4a16540e1857f064a14c41e58b9b04ee3e3427584e91b0e13ec6d146d59a86055c67c467b84e2098c03282c10afa00bc207806c89f713ec73e44159cfa3b52036c0891dc23c4c6ae80270cf636ba017c24704e2019416084f704de10541318089018215f403686eb005e1b5477986ff9b761be650b8e888dab091c1388065058213dc137841504c60224060857d00da00bc1ce86f91b7a1b5468046f984e213dc71e82c10df2359403c8cfb09b91be6032826304e2022406084f71c7a0b0401782470d9e1db467d87e08dd700bc7958d730dab001c3b686cf8dd6039a036c06d0d9b3be40ab8dbe80db022406081c3005e0c8471e86bf073a1b0c0368da11aa23b9c8c280790ec61db40068f650082010c1c58e5b1dca0e9473e46c382ae36cc6de8d01000e1d8c3b38f610f9e2adc6c646bf85e23bca34bc51113c5105620b806484df09c42be82c100ca098c13784130a8a10540448ee11b5e3c4c33dca171d0109be138857d00ca09bc14e815b0cf644c4770467b882a0192335c2cb1d15190640f89e28c4f189c0ad81591b39189e6db8eee8a8b00ac2a2455192fa0b844aa4545804e00bc67c44f78aea0b0c160826f057e000426f902f23ae42c422dc20b04350b061378065019609c413182c0889b00048d2845b11b5029e05384aa86e306945c142f182b6055c6dd42d1881e102477942c1a542103c20680891d0236bc4198f1285470b440f9409d86ae46946434099999e017c453406584de02740328d151afe009470682631bde09c405982470132377416582a3074238c2151c64702ba463c36a82f0813b0264137806504e202cc1318def0afe08fc71a84d11bba00cc04e8e2109d2383416588950736389a04cc06504e209bc04c423f8586336c032826f04e2) (ReplayFast.packedGroup 6 0x23c13b8c85176230c48ab853322aa02243db82c90af209122abc45316f200f435a87630aad15862298b79007a1ad43b1804b0aaf00d42a2cca9189e2ec201ec033093e127419e833b007a339c1c08f8088a72ec424f849d00860cf435a87630ee61e0c012838b198e02b41cd8ca8875f1e243cd83af0cca114a110c2210c3a1cfa0fac54d012614ec29e8499197e3ba482a80250f563edc3a18fd30bea23a48ac8041226a1b4403d81f48a8701bc0358cb118ad150600780172465140e7408d5d004a285a27dc713043513e616184c486c303bc089816681730d841b280b886c313e41b0835f1ab113e66a98efe89ef041c5bd8fb089b310a45e744d3878e15f205fd0d90a0602fa167c131059d13364688a511486463452b44afa4a22692226c0df1431000e001844c80d3000c03444a7800631ca250c0032445020600180808853000c612442380062cb2159c00305650ae600182b88513000c1444421800647e220ec0031165014e0018052882b000c841441380062a4a201c003202d0ffe0018c42831b000c0c643fb800623521fcc00309f1035e00180d687cb000c68943df800640421c6c0031f490d8e0018db08683000c6da433380061812184c0031ac50016001800482ff000c0bf430580062db2181c00316d10c060018b6285ff000c59842f1800629fa160c0030b190a460018a5c851f000c46d428b80062112143c0031cf509c6001872c81b3000c06c426f8006129a133c0030941033e00180ce84c7000c1fd41a18006068211fc81b130908be10e85a101c20262115c9e108822c32102c00323be29a20ffc1bd0d49036e06d903083f700447af41e380621e1204fd03d057a178c3558c6f013e184c185823b0b91073e2ab85bc833b093c12880b283272ccc79389ca831708742d0809882cf000c0d78c6c82cb06ec383415188161034059412b899a018a064c1af0191039e00183fe818b00bc14381c8813300bc13a4063805e4222014c0091c02018c04c80631c1a002470080291be6133c0628d0903d60dbc6bd8e03004a469a062c06300120df47004063801215f4700402980c63f6a004c0291a12000400492730066495c70183571c1a37442998d7b005a313c2c087630abe3d8487b81fd227649d4535821a801300a46848e0d09ae371400483631af6380c01680e7018a0cca073c0291a1200241b183591c0500260148d090066000470580e706ae0d6c00440e79c1635ec00080291a1200cc92b8e031c1a135c01683330ece1f3c3b686d90ec61ad46e284eb178e2f2c02283411ba23d8401684eb09ae0c842998f8921ee21f48b783f9174a2f742b0856303fe068c2ea80fb07bd03163b186b509de01141a0841900020e042ba8073153a402481b8e06815b135c199402986ce383426b8d7b0fc21d9c3e7876d0db21d8c7b286b500522f1c5e580ad1c0a14c403c838b1f72173c7b8838d09ba02542a580b10d1e11dc099862102be1bb437887890f361b943e087df19764184211914f0ad102b670684d71af61f843b387cf0eda1b643b186b51ec200a41c280ad1b8a374487b8f8922de2f740fe80930a9a437c3478fed040a380c7db8cd517ed02b670684d71af61f843b387cf0ec61ad47b08321178e2f2c0df80ad1c1603140f28df3047e3ffc6e8800f0a6643dc7c4915517ba0a3c0e7854d0c461a3c70186fd1ed217543ff40c580820f9470640ad8082383426b842081330dec7054009a34a380a001c0090afa000a032c32500f22cd2004c30505fe00041e4821a8007039c0628321000606fc0328099001231fc6708b6f09ae00a40208b4f174e30ac6248077142e1b4c0a681570d762f9c05e803704e603d2004c09900ca03142718b4f00123f24604400982a2000c0958b5b02ca02b4004412b800640545aa8b5d02562d5a04cc06501ce03147e68b4f17120262095c2cb0339026604c8c2b174e31fc6708be7189200b491d40998316064c0b3803309a60544016812b03c6026464041e380060c0417f81e3177a312c619815703ce2b2431e8cce83c70b2c0ce8c6324762f0a0cec00306020c0c0f391fa82a3000c180830317222e2c5c38b8f04f20b2c0f389ae8257000c1818c19182a2edc60b827902ae079c489406580ca2d3433a867d0caa000c1808303060a2e445c58ba9175e2e1c32282cb1391019607380c5061219d433e865500060c0418182ff00ca04ac6708c8102a21a0c63181e7133a333c0788c3482a300bc8a6412b806604ac61581e319ca31fc39587cb082e3d845f3915716be3122095c02d060a0bfc04c8c19185e191405d821b0abe150c3e9876b06660d5c1ad91a51841026605d8533000613ac0168321037e0c04181830505fe086c2af8541052216043e5857906ae0d6c7b08073234a0542032c0c5005a039c18486750cfa1954032812b01322d545bb85332366205204cc02d06020bfc0b28c2b03c6339463f8645159220540a6809882cb00b400181cb0d0e067417f826f0abe116a095c3090cea19f432a800306020bfc6708b71190230b41b481e900ee333c0a684dc80cb0c2400180ad025605946708ceb03d201920b2c02d000600246158ce5234631fa004c1e90011056e000845a82a3091463a9157188104ae0168b5516e22ddc26b909681cf0c1417f8001228d030632786511e0d01a634486168047))))) (q (q (q (ReplayFast.packedGroup 6 0x37606e91d089370c6c35840278056009c67b435da2a63efc1ae4463a326118a1f0c02f1ffd0d860d583e086bb231c47d82a511c50d6e019811908520e32064c3610191075605d84df00660d72047c35b011e0e846fa408f9af200b40ea8d070902023c6fd4481817600cc26f857507020d76413902b221e01cc623910883ab00b4198805b0902126c6fd84df0aea149c27a8df706ba075224dc02d011f023c0ea435b9af2126c6fa802d1bfa135c1ad449b9bfa0c346fd84cf1af2032c683802506b735e46fc8df305a619245648dce811f0da41ad8d07011e37da24cd1d30bcd12061ab8df5245607566fe8df31af2373c26b81d488a7173402b43df89c60f7a111cf8306aa13f411144018c9e194413143f7857a1e3c1c0830a87cb06e408382c51f3a439c70b432b830a0caa1e1c3c307ee10346aa43c39a160fcc687438f837204145f84389806e09cc8f18a3f01e90e1e00081071f623f94092804d1efa2f3a1b5c3e510150d9e94f859123710d660eb8d56869f0d3c1b383651add0d3e787836b1ab50d0e0dd8bda867f000445a42dd9ce60b7448b82e3137d0b7617482dc867b00142594221822a29ea004c00904410cee0048534815f0024057433580123f0214ac0090a5909de0048f6883bf002489a418380121f9a0c0c009030505e600486e4827300243f640bd80121faa02bc0090f81010e0778166807b0d441a74019a266215c6e1400d837244b2004c009073a010c00680568013010c02b8009001b10342028be28013002424180090086015c01e800d052a2f641c483f31eca2f7c1df87630b220fb45f79189189e00645f4872917a90026004849b093204e458b849f165e0f0c4858179030219a433083c1017904e624d84990012127c1de8b2e80130024021805702720fcc5ef41398272002402b803d02ae100463b4139801204e41ce803d00ae00b40ef8277080232f2004c139001a1644244839d0086015c01e829517b22fbc1c487870e3249941358009177e455c5dc4295881a015a0aec34518a904e601e80570272010c198849f09320e8c1c7897b252e055c0ae8be28273053402b8139073a10340efc043007a015c016827717b104e60ef83c307820ef402b83310cd2126c0bc81810cc212641d1838f02722c5a0efc49b0932127c5978043105507063518684812f17b486a4057812e366c02b409780ae00f404b8295193a325c2ba800d09b60d5c82d8c0118e2328c0ef87a50d6a07043a08c8a852b025c64b803d1946133c638864903be1e9c3e88bdd1839025e651800d007a0e7464780971f9a2f4204bc49f07161e1c36c807917ca31c202bc097077a0cd401e804300ae025c14a849f093612644158b2e866b0f1c04b429597a20f1c24f8499077a0cd44bd40978086015c5e8803d052a0cec64b8159012d0cee24f849b06760efc2418b0486770a5424c805700862f4401e8973066b055c63842958086126c24c81b510562c5a02bc043074205bc02b4277871209163048bfe80af00f41d08057012e05640ab8c7a812f127c24c8245078e0ef44bd405784ee0e6c5ec83890f021dc402b809717a909de0068277066a2d4213bc3a1001a0cd42048b6a848b127c24c896d077e25ca121c4db0efd07de1b78ee283bf126c24c815d0c92120201ec03d16fe010e7e6800c807b00f42048ba2807b10341d08b98801b010c006803d0742101c5d14057893e127493f4043808600345cc800d007a10445d14043801a0e745d58b9f0a620e1c7b287cb001a2eac01e872b17250036006803d00ae010c205857d192d010e021803d08160e840ef839d191d077e24f853107163d943e5872b18e1070624f849d068504e648580bd967642444fa4057880e00f2021c245194600f420383a119b100360068043048a328a021c03d093a0dbc1bd837d196a338c5b984d10272008c632400d86ae00f4006849f080e010c02b838b0f061e5a02bc40709aa127c24e84990086309c2d3844680870e841cd8cc0801b00f41ab849f093a00341c08375048a2d846458043067a1dcc3c1838b00ae323a006c00d048a3272006c245007a0d5c24e8499001a2d841bb8c8b067617dc1ac4057880e0e7464b400d804a00f426a8357093e127402b8c8b06460cec274813900861de462d8719005e31c460e9157038214cc03b9155187a0cfc00682c90af202f41214057807a0d5c14a849f093a12642fb80570c2a111c3ca8f650716323c1d889e880af17dc14a802500ae300402090051741015e7de850100ae3cfc61e81df04ee07f460e853303ee31c214ac02509aa07a40f58c0118b600bc6388c1d038214cc03b829519163ef47f68f3f187a07f413b81f6852b1274191833b09d20a543bb86f7017a15e42bf8c8918790d663ba8799088d0916205803d99da00f4663839b19520e742028cdc811f01341bb8c04807b023c01e8ca909ae4a1c5d8403d807a025e1b7857c811f00f41ab809719ce0d5c0478b7906d20912047c35712a600f665c803d06ae023c673835b0489023e65c803d06ae023c5bc835d048b15f4654408f997200f48a58359195100f62298b79007a1ad43b1808f229632a45d880ad805a02b2047c45316f200f435a856118221d8c673808f03ce31ac0118544811f114c5bc803d0ac230442778ce7099e155c00c81bf0ef21c643b88323093a) (q (ReplayFast.packedGroup 6 0xc0864019803202cc01482511bd9006600c8e9b04b6022200cc24f04a500565e680059f9a49f407780f1039212f47e6813d073e401c7ed80e9035e00040028c470c2a047400a8191113a028c10d86a9250a183c807833d01720e0c00c8d10802b03c48038fcd000a185408a80ef039212f47ed80e7080603741f8400581de03c40e484bd1f9a3f6c07481af000a0054028900f00860bfc1f840438002010a028c015000a03bc07881c9097a03a40d7800100a2010e44e80430435014608980ef04e2059c06e804d0859010e000819107920a3a00ac0050226047407881af041a3e9c2a292750cde150c03a8b7b06ae03bc07881c9097a401c7e68fdb1c7a04f41cf81b5029a403c00a89f10116137472f8ec503ce3c4200ac08b09ba19cc071825704a23a42002c0ef01e206bc0028015025215141c981c0802b03c4002820d1f2e412c0d78217060e03bc0e484b9200e3f347ed8e3d000204f41cf80e901c206d40a68115063601440bb8cb1008605b403a807f014615746268413031a0d5c029822d002a13740454015802a1f1485786450e561f4c3ea86d70ea20bcc1288d8f011a009469740539c7a048402980151b5e140c770405389ba0bd2028c0f1200e3f6c07480ef036a000402980a300a23132029c017022a03bc07881c909763f6c073840300a60162002c13d073e03a407780f1000a22740888115058e3c0c110411181de03c40e484b9200e3f6c0da81af02523ec40818d5f047a37241a9400581e23f6c000821b021e03bc07881c9097612e409e839f200e3f6c07481b5035e0b1c088823d000a058c09d8053827e4162002c11500a6039c051800507d108f61c181dc827b03bc07881b5035e000409e82d908c60bc411e82c7039212e40298f4104360f240ee423d81e20bc415d823c85e30bc4231c13d01d203bc07881af113a442c16a8bdb0c6a26c2178c13d01d203bc07881af039207e425c823d05e2014c409443b88c64094233442194960b8451e43d3835a06ac47d400b84a2002a1e8c0f109f101a62ef8068879f09541e9432783220c9a1dbc0110a9d0cbe34e83b6817702ec92b42d789be40ba132c98f1162262c82a87ab0f36256c8598986810302044d841c19fb631720d9c4a90875062e1838584828b041429b41378b8a07842e04121811243e405940c7826e281406389fd02421abc00081b5042e231c4928a0103461a3c880817505de171465980e5050202cc44c89c713f2083494a81490e2626ac3c280e704ca0ee48f741378242031c0ff89fc8243031c4fe83c713aa031c4fe81b5124a06940908a010d3a04dc06389fd028a06d449289d505be43344e341458242031c4fe81b50c0904de18a89e113aa0484500869d018e27f41e783bf118e33144f441218c92031e06384a902423b645028925026e271c0a281b31402062c10a88c68317188c09882e70d221bbc82a817511361eac0c587ac8367085c0a2c121018e275430280c70952048476c8a05028a249209bc0c70952048476c8a05124a04dc4ea8605028b18240e089f8826f04dc4cd80c70952048476c8839106e085446385bd042e280209bc121018e08341088604824312a40d98001065e275409b80c707a245044c98803124a1fbc4fc90b70f5e3d0c14e8ffd0322063c0c2863105ae231c0d38145084204820a2c05b028a3e444f48c0d1b150f4619781b301990cbe00088c7026e18c40d98a01107220dc106899b0dbe41542358702826f031c492847b138e06cc5008001118e41543da875f026e275416f908a826f031c49281a708f6271c0d98a010002231c82a87ad1f6a3f5409b41b3818e249423d81b283eb05147ee41b3842e2754254832e826f415c0ba40c7829a20e441b8a3f140a1a441e88a010c8e085410688c7133606ac17e80930a9a06cc4fc846f224632fc7748beb0ace1eac36f8025099e07d47db879b138e3f4c2fa81370c5201dc369804102f2031c35d4647947e28144ea864702ea0bac30e46478002231c4ea8a3f140a11e4819887b13210f4610b89d5147e2814254847907a2191a324c3cd13f9191e1e689fd0c3b11e486243d1865e281418382eb05da26440ba887b12490cbe4fe869f07a2231c0d58c1f0956200c3d7829d1e860f044f48f9100b628fc49282df138e0cbc7e6901f1ff91826099869f07a2231c0d582ed04da103c43041c193fa07043d18a04838312240e04605940a2494302860913c2000450089d505da231c92883bf13d118261e38605924a275450289fd1db21e8a0c5c7430fae0384893818b1fcd180e34a8fa288e30b1c0dd84708b93103404745c3a41635722dec6df20a916568f783fe83ab15d40ea4487885243021ddc48705b5081610283ec869746fc06c426d8d26202442f410d821a0084051834b04da0eea1f7ce1f07dd1636953882c8b071adc30a40618cfe01841dd4393872630da2bfc5730002049c195828e8ae700cc01b812687270e4c6af456f841a281a2b0c2ef12e610f44b74557912605d22a2c1b91f4e19bc3898c4703ba0e1e0838387086114d67e69143024d14b61349006871303542c88388818303047eb414580d601bc0a244ef8b4613244b244d18b8a470405942f18cde19dc33f910b05e112ce3358ef684ab095c12a80b2893f41ac823449d80e642821dbc6990d262d2201ec3b70079) (ReplayFast.packedGroup 6 0x6a44af4369a11a3e4207bc0f71e2e0da477e4039806a046c2318fdb04e600d408d837b0c2900d6011857d0072049c2a08034807315f41bd837d0072014430a827305150df62be837d20bd118e77180390b05115e00e8011177510860a88d5d081e342a202c151237903b601680ec88070f6c58643df815a1f8467a43678bc20d9a1edc50f0a26031a1e8c63718a50f3e14b85e7040243645be43a7a10e43ec82a4397816a1b6c7a18fb70f5e029c32d423383b208cc1cb439f88ae11ec1288abf15b50e4e24b839d20e50e2e3138e2e86ff040400080311f02012c82b837f00e64774884437f800200c408080731f02012c2df85b720ae000410d8caf17750bfe35082fe86e701cc1478f7d02950d8e4ce82c724510d7e91a819d06bd0d8650581cd14650d7e044825b1bc90c0625283008567171c531859105650d6e31790ec86a70b447e68481024d0d2e54d82a515c50ce672883f31ca90cd623585c117fa163c23283c7047d0b461688f4d005e450c858860d066a136c000902f23ae116a19ac02f0c1a085c19c4243835206944574225812a03ee2a58fad214501161128d3319ea00b4121839d1a7e34dc26b80790a6201141ab83c7015a137440a8763029a18f41ed4045848634fc1128cf501f60112121c2251a66101469d422587420dec69d8ee30812023a07dc2430d0101161ce8d370aea136c82d8d1d037e34cc05687631eca01e493d838b0a621d9c3e7876d0db21ad426b802d06422d641128c1b0a4e099c27384f50c361bf469a84dd1f72173c7b883a9074e01143ff813303461a3c35980fb0baa0cd21a1ca3907e20354385433d82b22b2218bc21d1fe50c4631c8fe885ff194c30942f5820e3e72178c65d0cca15a2165c0050a3509e645088c308fa232212bca8d0bb62ba2129c63d09a1094682a87af1e8606ac7c881eb1921032600290da80df01ac03780c8849f001494d424b837644b201ecf3b051603d406a803c84930b1466d423d981e3f741b14227837223b2110c0950a960d820ffc005214105ee0bd8923036a27ec0ff82198882031a0ffc221140608644e981ff13ee05ec49181b513f601441e8829d135216bc89b422182f628fc491421982f6010c49141ff82f6248c09fc13f091629320bdc17b13de07fc21a89fa83ff05ec4f78437044105ee0ff81bb02f6274c10c8a0305da089c2f08229053a0b0c3f889a90eb203942d7873504c108a627b8386844f031c0ff844304430f1c4ef4219865207fe00088c5034627ec23d81ff140627ec0838001118a10fc22089df018e3e741f28b450d42178443c89e713a6098c19b80950d3e152480941ff93f611ec21f844113be031c1f287a313a505ae002816a82f7311c0bd9101135105ee4d5817b138a091c0638001118a068c2d580e503fe280c2e282ef216a11fc4fb8ef3252a052431d839d14e105ee06389ab137205ec0ff8a02842b2b5c1768976840b0ac44f141db800a4a620d0c97f131610d44c0418d8cf219b41ef412b80de01ac61b8bcf024904060028001093902f60a2913a8167188c4098cfd0b9a087490c80bc810304c4311833480430834010804b03b642ac93a8219227613047b9807584d20e3a010c0430042008c08e82bb25420474059802f0046202c0b880df0112093c0a88e81044236ba010c1b9004200cc0e484bd1fb61514021820d042a01d4040832b1e9204941438101235d0206035835b0766165203ac0210a8a06e410a820d008600cc6af8125077a0ffa010c1b91f4e19bc409854500d619b410a820d09f600cc0e38663045204ac089848704d202240c6837d0ce219b429c8033004201d41ab808106ee133c282808903863584336866f236a10c42d284cb0af2167c8908449040a1bdc36081a124f636ca0d0c1c30dfa1d8c0d080ad1d01081627584e91cc106860e186fd0df61d8c38c80ad22ae3b820c6c35701020df41c08d611da239946de8e8b1dee3c742598e3d1e2209e41138a85005a160450888df21c626ba095c1b91e921514195828704ea0df481c40d9834203643194081890202040198f81009a3c6c6068e671e560d7c11e80630256429408e8ef91b7e3a34059815700ee1372040c033040a0204789837306fe008c78d8f2b1da6445c30a8fdb031a3a3477c826903ce022473382cb0096078491f8141201e2b0420d8f248103081401983811e56092c0e484b9097a3be408e806b02323b4c88b8615031a079c0ba8e670492013c040808884970e04795802f1da6092c73381e70319092e1028ef904d202241c08f2b1b7e012c2438e8d1e3e1c3c66b423d9e56445c30a8ed303ce031a102d24d040908861658994840b0df4789418da22e05de30a80c682df08fc75840d381a6001407a40c5805e03140078cd082db188c1884167912e104a0b1c5d121a904f60f581e9050904ee7ad8a2a82430f3c125411186960812086c0e5011d03c61588511097e0c5c33387fa81df3f7482f834281d33e648d8909c81cf001478a40e38f12466206ec3d721c1028e0da80a3149200bc02840a3800a05bc24a81b5000a3d5c0d7904d1e4213147f180cb17124a82038c0711651023690a84208117081c7f6407f8b3a170a02cc01d2441010e0218053800a165a028c0050989010e00a81af042e00148148c4702de000403981b5035e0e741ea81dd0066))) (q (q (ReplayFast.packedGroup 6 0x2fe080802f0afe06ec2a281990336138c240802f000201cc7be8947006630342bb857107f6170405f864f03ba118c61c8cc30a71066e080802f065615f42b88577005e0fec04c80331f0201240008073128e071c0cd90b924de0c020cdc00100e646ba0ccc1d5005e00044a380331f020124929804700e630348c184b11fd24a9c30a858d230e116c2da8f31073a20720a9d07f0002251c7ed8390813b1854000809d12a211148c54101820204742a28119000a00040198c0d04e609a40e3857d1f020a3c023815308b6086c33f8679047232bc1b9859f08ba000c1d14153890204741e68c0d0002044c1348293128e15f413981530a8a00cc30a9191023a151408c800502263b1c0ee8e3f085a037c00182b51d61054e002803302a630340008273038e251c1bf89090aea17442aa417f81aa07fa013cd4f02fe3f34013417f8336352c2038d50804f00a4013819b19e206646a1839b1a8e33dc03c8d4b02fe01742678bff0da234947b28ac908e649ea0cdc1990742350a0ccc3f3081a102c6a4802907123542069c03704d2034a0bfc17f200e00a47ed8d4306a6105c6a8417f86a635440e2840b0d6e350a0a9cf3b1f0104ee15582ad018d04d610b82c681d30f34074410d95ae110456940e9842e04340a980e915a603a451b410d81d22b4c15e8a3681d30f3408682bd01d20adc52a80e9026a2c84086829d12e60dc43ac873505d216ac90e41358782000407481b511fe0c1c08682bd0332041414e8b0710ee016c0ed410d860e04342f8848b027603a4000881302fe072c0d48b830eaa3edc1e683c1160e41a409a410d80a204ec07490bd043a066c1e689dd12e606dc52a82ab079a25cc0d9810c836f0f3462f8ab9096e0de459141b38d5215d47e6861083370f34590417f879a23fa09dc5e30bda119a074c0e900a206da074c2bd0336200c23580e9095200040eb817f056e48b4351861904c618bc0d98f79078204ea0bfc6a30ae204140d781db1efa01cc0ee817f064e3de20ebc19b100611ac86c80e8836f066c401846b01d243640a9846b0d4612a491682630c5e110481d419b860e0a7424581538aea47f2074c0e9034a057a074c0e909520c1c2458e3f100503a618384a90696000407485d902be054c15589711262431462f82b482a7057c14e800101d2176425481a50336178c0a941a5853a01420cdc30706960a944a141538d52185c0a985210a3a15b431b826682bf12a4401846b02be466c40140e981d224120afc37d1c7d04d61088a1e81d3278c1e083cd164603a409a8435162904d65858879020e39f46508a99054a0ac4401805b03b646aa074cb29079a110459140bb83560dec0da8ad2813f03a405d81b5063e04d459383bf0906027a09ac0e908c202ea074c0bb188e03a207ec1b90bc20e1a074c0bb03b22b5205dcb2501fa057c00080bb14ae03a4050821a81d304d44ba815f15aa0694592869903360384074848f09062c9c9068b190b4e2262074c15f026a25d40748329164e483423f8eb083372c940748bc508722c4205dc13512ea057c56a8b2501d203941568439011e066c5888b1922d2120c01880bb225d057e074871301fa2c9209ac15f164903a6074829d00020afc161890115aa2c940d48b830eae1f5c0af897508822c7c1948b27241a11fc2d3813504da075a0afc1b501fb110458f40e981d225d40da8b1f01fa311c2208b2481fb03a44ba81b5163e001452b829d15aa3e6c3ab87d701fa06dc59340fd836a2c7c1758bf30882188c59282d9157503a652b80e905d22b5418c82e315760bbc59386a701fa164c00082bb1e6e01cc7fb40fd94ae03a41778b2705c640c455d40e994ae03940a680290afa00dc7e680f501630354688409f963225d423b862102662c2431e887f1102000404f8901152a068c04a80b11f960214043816515aa03a413684330c9a16b407e80f911123e2a058cc47241901ee16d82d504d6325202ec07b1dba12cc02e8d4d1b3a39d403d8edd1dea31f401491ff015f01dc26b80af09b9017602e8eb3005e450c08e84951ded01ee211805d80ba00a403d840d1db901ee065805d053a049a02ec29d1f9a05dc1e583571f9a3bdc24e84a51a9a36740128ef501c239d403b8533097e3b741908411015a205c07684dd102a1d8c058805d0c7e3d8403d815f219e43da25fcfcd1dee0e842038eee87970f2c259cfcd08163bda252cfcd094a3bda24ac49500511296065840b1db912560658494893b135477a4495882e3b72211c0231d6505de4398176869727744e5907d22e24312158c1ab141a3e42154c34b05520ac45454391933a3b1a189ca6308450bfe1358fa083b30c1c58f81d914ae0bfc4ba82d9147e483c30e8b2685ff2c7c174847b2189076618382c303b225d417f82df241a21d455d42ff963e4314235847d164e16ec17f41d9963e00140d78c67086a2c420ebcabb22822c620b2c2c50e2504d631183128143125454b813502ca06ec082829d04d2071c67e81d7218202848ea4135893a156c54b84951a4e0a74000848b08b6071c11a81d90996075c0e28d27072204d4134901f04651276000848b07a912566068a970002122c14e88130cfe01cc019889d08b5122e54b829d08ce3fbc4ec90b888cf0f340ee446599764214043853d1021118e8b181dc86fb00148e7437b8346) (ReplayFast.packedGroup 6 0x3aea0acc06d00ee000c1e483c71b2a0e047608ec3099e0ddc75c83570c7a0d7c035815908d60e742448ebb0a620b242b182b305a643d462a80590cde19fc00e830285a718f41588c27075221dc924921a80b3000c913806b06ee43d491f8c5500b219fc0958f490372056a159c00307023b041e383c900d60d7c1bb85f70a223b144f884e305663f3487a923f20ae3d2433f815a8593133c75c84e90a7e1f2c3e686b50d72145c22084390ffe2cdc91f8e4a82b3000c1c0863d03ee36547608ec3099e3afc1d18159085239b4047802b06790566001806b07020d7c1de83c706ee00cc9138159073212ec1fb848721b20b4c8cb81a082b3051c7bb84d907c6023c0ac81a083ef014c0014077819601b669f804599ea011404780771a6601b469c83fd059101b603b8d3300da35041d082fe80db07dc69b804500da023a0fbc077073634ca022c0771a660d9403b8d33074234ec02284071a810116298832519ea01dc699804503ee09cc3b283891a7a34d41ef8d2d1a72133c27486c10386162437b43df80ee34cc1d082cb073634ec69c8a831a6d0d961cd8d3685930e8469d40779a7e0cc4699807701c2172203bcd3307ca35040228d3d09ae01dc3b1836507bd01de04783e51a8233d469180771ec216c41648ccd1a5a455c01343e59a46105c1f2808e882f105c69943e581a634b4005802685ff34ec67a8389011e05641c4808f0056348c17f8027142e34b2036c06d004d03f61f280fc88c31a3428884610cce19943fa860088c31a342b487dd0fb61fdc3eb846e807f00fc020911887f704740134167863e1aac929816721850d7e01d8614847b08f427a84fd0c2d0cb6020816881f303e419641698a6601dc0128067065a1b1c3658f610dfa1b4c46585b082a305441af40fb82d203ec524416987f605a449781a30916292c230854b012a1a6c220847b202610d40ba833710f2291a07dc3c70916292c521846107f605a449781a309b6290c0b4892f08c2122c525819b02ea143c07d9277149103ee1fd8a43033605d4230848b14961a54287809509a6123c1d1838501f5136e527868f172a2682265c33716c9118652283bd14860efc230448b879a136c52783fb1492122c0b4892f0792290c87f87af1e860f0452284cb1f21136e1e684db0792290a26dca49033611140ba416987aa014c521406f800a05a403780c88997017c4d044c5833605d2230c43f14910cce0078017037635a20cdc19b00761af42e88ca4833700ec2308cab0c5a18ac8d08a590a52311c0cd403b8b7216ec0e4803b006e004c19986a10cae39e440e4333988e0cca259c4cb00e50cce2d985b90666154c26243338b76193c19985b907ef15cc0e4430b8b1612aa0c4c189096502ee0d480ba81fb0b1407e404585a2011202cc01300b103be15e80ef06160fdc0ea40098bae00220fcc0d303f11346240801487ab0d5c258421f86ae156c1ea417d843e05f2258c0030029036e7f080da883f107c19b9216889f0e1422741d788b6168c0eb84b0899b039444c44cb87b20662264c3f903b9042e06a810a839f15640e7419f854a067a023c6ad008d131665780cc897f3f6c087446f8bd63fe2122c12700720e0a03cc17b062a43143ae875b0dc21e443ef824500f211e412c424588f227aa03cd0c508d6016c423908710b2009403c80c9124d01e603c846f048a49ea1b4c17b06d20dec490891b122e227c8474369897e275c12c89eb06d2425225fc4bf06f227344e8809508fa3ba225fd0950bb21d744f291e1051d075e0d481d6896f0dcc5588cbb155500060009114872f00041cb42438002090a13cc00104f10f4e00083d282230004088426580020992259c0010b2912c600084ee894b00048df449d8002133224ac001221102ae00080aa891700048e54477800223aa1ffc00107fd11ce0008bf886bb00041ae446780023782231c001114d11760008f7c88b70004264444d8002484a219c00123dd108e0008ce887ab00041ea4411800223721fdc001119d0fce00088d08797000446643918002235a1c3c001117d0df600088b686f700044504379800222ea1b9c00111cd0dc600088b8864f0004478432180022432180c00111dd0b8e0008904856f000445e42b18002241a156c00111f10a6600088d28527000446c428f8002230a136c0011205099e00088a284b3000446442418002239210dc00111c107fe00088a883b3000445241d7800222b20dbc001115506ce000890e833300044794153800223da080c00111f502fe00088fc813b00044604073800223d2024c05d03d6009a023c3530c2d000e0808033181a00044a38f8100e6011c05f907f2286072425e809d0092000c0a9882f079a116a0a9cfdb02a5000e0248033013a047c05f8fdb2286040465b8003101501260198f81008e027425380bf039212f47ed9143009200040398f7d128e040460681b303320aec162804307aa46bc2188c39089a01820d9c0331f02027405f81c9097a3f6c8a18049000201cc4a381010366494c8d741b3842e00040398153858e42e48d7409d806602fc0e484bd1fb6450c83f8f81009200040398101181a34a42bf8545098a06ec0d981b702a602742e88298836f151419580e90482048412c9224836730340cdc001033102fe0008101181a00bc2bf8545037602fc0ccd11507a9)) (q (ReplayFast.packedGroup 6 0x44c066819704e2051c24380d3038e47542398141000a032c1d1846b06ee03a468881d50dea11044c4426f85520a9a0eac0c708ee2b1437a82a904a20e2415282fe822701ac24380d3038e475408e81190226001402d8713041a49240108c4710a619bc136846b077a0e045bd81d50bf617dc8b3802a83ab031c15881d503460682136c0cb074508f63648c470319081633785d10e361b220eaca25072d05f62fc802082cf0b6c2504071824a126428a8070820706d4083824b217e225c79d841306a100d600181030586052c35583bf006a0d34148929d142a46820a5c10702ce092a01ac31f0906040c0dd8035024a02e4303842905a23d3459c41038d5606ec0928205000645a4094823d020605f2025c1bb040a088c331831f036a430413784830096052c0ea91011fd24a9c1dd88828447049c0798d68840b0c7c22e905f1fba2eca0bec0350172049c8609006824b011c591816b15b205f410280ef024a2a62102c16b15b205f41028b2882fb05ac56c82e3013e011c591817d231a0efc585417d8a0a05f40b58ad9008e2c8c0da897905c6027c1368b2901de2e041df8a99162a2c2c07f83ac807f00fc111417d85c605ac56c809f053a05f48c68b0b008e0efc591417d82fa2ca4136c697013d05f60b58ad905c6027c14e886d0eba1bcc0238b23036a25e418f82c314b6120c0be421f83fa03320bec891163905ae04f89e302d605f414e82bb058a2a6459485190ba614448e38601041a1fcc2fe8a2282fb011c3898b2282d7011c8808b22808f0b8c10f805b013e05ac7d48a23008e09b454c416b895238fc0be846b02d505f610f805b008e2a64196809f0d360b8c14e82c5058646ac56c8a5b05b23e6c8948abd226605f210fc21f08d603248d5421f808e2a641968c47043d049615289e2808f0cb425485e3020a0af4092804715b238fc8628dc320460ad2023c2bd0bc6011c5fa432d88822ca215bc32d0be909b6106821f93c6222c56c41af856e14441364125835e00140924079833601441e3894d00f2275c02883c7043e0da4862421f833627fa03cc051078e05ec347863d08ca245c10f83a500f20da60fa8cce80f3245c49081d700f20da2232c051078e075c0bd85f108ca17641bc84ad077a2732256d0ff0f5e1f7c7a1847d0d1e152c04a90d31922404c7c8911b010e3cba232c051078e075c31e85f102f60a3c4e882ed212a087c3ae83a50a962e5c433879108ca0da210fcf6b0bb20ef44f241f583ea0c4416d403b8076087a225c03b0895129e01d84b686d300ec1b44079807601e204fc03b013d000601d8000880700ec201439780760e5a121c03b04850d8601d836082f700ec0bd4071807601c2088c03b0221099601d8264811b00ec046402180760082197c03b065d126e01d849a893b00ec24e44a580761c02115c03b04550b5e01d82d6893300ec32040a78076029a0adc03b02b5125601d8494891f00ec586448b807641ba0c9c03b032511ce01d8472831700ec0c5446f8076472221cc03b108510a601d8a9c884f00ec8f8441780761492203c03b20690ff601d889e87ef00ec27843f58076475a1f5c03b12b10f9601d91f287bf00ec8ce43cd80762a3a1e4c03b12710f0601d8a32876700ec53043a980762b82156c03b05590a4e01d8292873300ec4b3438980762bfa1bfc03b14e90d9601d8af886bf00ec558433d80762bca192c03b145106ce01d81b2864700ec53e43138076252a181c03b16850bfe01d8aa485cb00ec43442d3807621aa164c03b15d509ae01d898e842f00ec580421180762a9a066c03b0199081e01d922706fd0636172817482bf138c7f085c10336138c0af826b2061057e7f085c6829f0ecc25241358586185201dc3c90075043e103810881db38ac7f584c7093103a68909001203100ee001857d0076043a055c0ab094d00ee017803a80d3247c0c6403b8aea00ec1e08069209239f47a04069807603a47ed8003017100ee01d8135000612fa01dc217096201a4001810f0d5215c401d802f059900ee0cd85750c2a00bc354860f0bba01a400183c11ef602e414e8fbb234238f401d815f0be20f342af8dc304223e5402e90bb095a0b246c28c8d213603b40438b528077000c2ba846b007601a42b883c10d520b4c7bd810f058200ec0179264807700ec0a742d38aea01a405c83cd1c7d01a601185750ae20e6c35486151fd20b0427080691e61057e2be815f0586000c087415f8006043c16985750172057a169c3c1209215d4942913d0076057c25884b5000647fa0afc29d03360f344e5815f13b90b36160831303364992164c95f0f4225ca159c5c90055088e04880b483ef31e47bc41c38b560674044418d896a48da0acc0a312c9055e1118f3e82570e7416640779cfa47b4105405981ce075a015c06d00ee05640fb8003078e36541bb8eb9070200cc0358059038606345e7812b011e06e46ca802b00060f2476180cd1cda07f429985cb02ae3aba0c6c18d1d760e74213418d9d7a0e141d183f507263b147f4818c838736547608ec3099e13a4191801d05663aec1d18531092e11248d6878303863af48398fe9031a4a020e1c3eb20123a442bc81c30f710ace1ce8395047e3afa02cc00300d60f2476183771d720d5c20c90f5247e31542f28e4b0ffe1dcc3c18059003a0fb42248395235a) (ReplayFast.packedGroup 6 0x66c507802b009a05d42ec80d8809b110401540458a5e18843128f8c806300ac02280d9006200ac022c44102e900c60158031218a11e40cd832280630c1c0cd832305da023416c83c880570e4401880fb03520dfc34e802b134e435c02683150eba1b8402281eb0a263e440648a54808b00c407d839103520dfc34e802b134e435c02683150eb61f7c0228568809b066c8c582d90b3101161bf854b14be0ef4015803101f6269c86b8391054a28c465081cb008a24dc52a805f033629e47cc87590e1207ba022c1a5005500c6623837f0722269c018802b02ea0834504854d0126180c3f187d90dc23edc90140318722068c0218936805b188c09882f9005a09fc13e81810e8d00b631182f9027202f43a4827b224d00ae4d3802d006200aa016c37f072200b407d886d0eba1e44065839106fe03ec34e802d009a0e441bf89a701f621b43ac8739035200b4072802b06fe14440f48175057a21e40228a30809b21dc064402d800600b2018c37f0722083416282bb00622822016ca5506fe269c2898391009a00b407d80cd0d3a06a443b81f114be072c6c5402d809a29541bf89a70a260e441068063141201746b7854d012603447ed81f31ab234ac386870909ae00b437087dd016a3d440aa8ac881a30dfc52a89a70a2633fa026ca5502120e42018c88d146100ae0158031024d011688f8a6680630e441bf804d01f621b43ad87df006205d402289a720e20322026c9a7005600c40ba837f07223e5c51886c5041a2822022c391005601b40848a54806300e4018402b8036295442d805b00560cc40228031011d011602d80e1056500c60688005022e03ec0cd811307220dfc07d886d0eae1f5c52a849114be29e449b8ec71fd218542d083b110aa29bc0188045069d00c6018804d02fe41ca08bca5501fa10dc533411387220dfc2828005126e068c2b28481008b29541c880450213017c4d340d18722001449b81a306fe03442828c4701f6039641a80c881a3034406ccc4701f5034600d837f072221b43ae8791048a032e19b8cbb01930ef452f40c1803601b205ec1a3010102ae17d85db23b1020e1e1842106ce492a035c20d037a06d48808037077e0ffa031cc4719b5000e00d8002809f0ed4902403380ba112c01440218712008457d83d30d3600cc581813f12d243fc23e87ab0f5a1d0c7da87d722822acc87886ef0c460b3c00f8175045e192a019c02115f60f4c0808389091200cc4b490c7091a2b8c1c290870f261b8c7c8805b019100ce0108afb02020e24019802109120d6c027814315f6196423d8063244e081c0c98cdb0715018e017818f030a45e2027c38900422bec34d80fb009e04b40a48ab501ca3a7a027c38900422bec0808033967e29dc1c28ae308f60e9a010c389077e2b8c2a58101036a25a40d1848516061a3c04a83c715ae4244063401d877e2b8a00dc01b003a2e2402d804f04e60aca00dc01d09c62e24010804f0036041485e8e1f073a0f3a00dc01d06a6013c0198b8904e63d24035832b00c61c4c92481b9071a0a1c041801d009e09cc5c4832b00a2006c2f884e3073a0cd42ff838b0341018e00d85f100b60f341ae83c7131202ac1de8062815717fc11040638be209ba027d14300390086561801c80370074561801d006600845c487131f9a3d240358051249206e4623838d00360edc11b401b80c600747e68b89065600cc7a4802100d606e41c68083070a311c0638051041a02f400d83530e26138c02784c30b220f441328d8903ce0e2a031c021003a2e240dc8fcd065600cc7a4806b071a020c9248051072a20fa027c01d171200846239249194d008600e80330ede138c5c48021207a08d485e83ef0b820e7486c4021803a01ac27180cb0042419c8499025009e031c59581370182408421a8988809f00747e68b890656032c7b382d503fa419c8499025098201ac019876f03c201440cd80791fd2217400e80cb00660ef4027924b0892018c014840d081239c476d8f5922e63b5a031d20908c60fac21a839e809f0e4c40e4021803a00cc5c48fcd1e921dbc01080cd039e056a010c01d171201440198fcd1e921dbc06580c709c603341a9815b0472311465790f10b2201740f38338803b034406580330e16202c95080df0226018c01784b9097a01ac0298117023e03640c8804f026a00841f383ed1e8200741b1820d107e058c055402181a2032c950880b01be044c017803300c612f40298135097201ac08b811f01b2013c22f8021003a0f8c08c82bb02e6042209ac5f1033608f208cc80b0e1611640c883630bde083418d80ab0772098a010c0cb00c612e40278dc70066202c25e83e1080a037c22f802f254246bc44e8f41019a1294010831b1d9608b40c6851103860d82089c0d10226032c950805b056609544058bd3013241fc694840502ea05f44ce411380a601ac06880331e92032c40580df2542044c0e38fa1040a42f2089c38f019a202c5ce832b039209d411a823281a3047408c800500d6034c0658033022607ec844828b1a522f3c25c804f19fa03440a0820d02690506145814f01e90346069811d19fa001401980f501a201ac0fd8bcf1a520464065813524923e9c336826d08d220fa09ac99d0de9044e08e806b01a6071c24391d5022603340cb81411ca604d4933815a82830f1c0358033023a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c2a590ef027a087413b92952015020e07f82fb02a62b7c04a83650a963e4436e86db0e7205e402b831721dd01960cd802080c3066c57e4045803a0562010c01d00422bec1ef8083019214440a9902d01222b7c83887dd0fc61fdc3c88cbb066e42e487a92390b9a19bc33b86010b42169c32a8afc8043020c03284410042040457a846d20aa1eac3c480450156040404b90b923322b8a022c0c90106019422083d30d3604040108af508da41548688a1d00c2142428687af0fbe1eac3c4887110de2a4417d843515da041c0488ae30a9632ec19b84312236011422940618202008457a846d20aa1ebc3ef87ab0f3632441788ae30152028c03080ab886a2bb2030d0d502ba01841eb844e8147008457a8105012e2bb43fe847515662d9c4b44091877a0192041c01d06ca11041c440658106064c00e80c90146075c0558afb071200844378ad712d21a6c5ca8af52402017c77480b7193e24a404880870cca28d422a83dd00c902ae00e84430219028e51b80a281070404180801d088a054a03fc3d506010076064801d00fe017c04184430201020e0848329003a032403f805f017e1a3c0da81ff00b60f1c18f80ef04360efc241832700e6152c05581990106052a03fc01d00b604241e3807f01de2a2418f8329024a1a3c0da895f060202ec1df8483159a2b442a58621026602ac2bd8acf0056020e161916880ff0ca41e381250326042418083bf159a03ec19b80d923d1007600e831f000600740dd8483010601fc19883c7019a044406180b9049a43848a2912c822310a41a9842b0b39030e19880c30d560efc05c91a10521020e1e38111078e042400e8329024a1a3c18080bb063e03bc1df848315122b34568854b16ca02ac19b8879159d0076041801d036a25a200ec3c701062b5c084810106522c0c34780c903462e5400e40838006020c0898331078e336c0c983291f9a35c42fd806d005e3f241df8e11097202e48f6834d1cfa225c0ad4083878e06ec041411381920f1c084807f077e110c18080bb15ae41945664083a25a47a203fc1bb00fe0e8479a407f80fe000c08483c70192044c6ac8513060202ec0dd8f35077e120c56684cb0105044e001807f06a6108203fc3c7022610a40dd8f3500fe120c80c407f8226000c0dd8f3507420d4c03f4113837603bc1e380c90212000c79a83a11ab2144c5448329024a1a3c18080bb074206d44af83bf09062b3456880bd0a962d946ae80ab066e0d9c5674111836a257a084c3c702220cf4241831f0211044615680c9078e027c02f8329042e06d41cc81a302220efc1d48f910db61e6c83d8f8501ba0b22088c3c70213027c221838881f7152c65d8fab1ea103962918283195e14e2068d14106bd032e8a083728193032c4e883c70191032e22080ca819303440bd80c906f2272c06583bf139a107c06cc1bb020e10c48978c550bca120c21540c981922742065c0cb139e10d44e883c7019603464e784371395032e06385e1019627440dd822905860f1c001814a8197031c43c8337020e0de40bd84a90d3606ac0648345139a02542a58b652026016c0ed819b1299032621f89ca817b16842d78615058600aa04cc189083902360018d1e80df048403740779b1601da037c099005501a687f87ad0fae3ed43d5874308fa188c17386ef224e007c7f3822f005501360d1816506520a7402d802b196e11ac1e384830ad609242e2806900be027c0b591c70a320bbc02684cd163501a60b28329018e16ac67d816b1ec6276a026c5a908c100ae01583c70056013407d8713011a00ac02680fb02ca01bc0ba80690576467c2b7408d8056013407d816510b501be015804d01f61abc85f804d01f600ac0b28329064647042e281bd0d5e08341e3856b09060efc0888cdb08723c440358f22809b013401581b5017a0234034806f019212bc015806f060e0ca425a40bd80de268a046c17b00df01a40d4802b00de435c152808d0d3a0efc046802b01de01a45168b95145d023601580ef078101be034806f011a0324065809f00be02f2065c06900561a7443685130eb2294439c887700b607a40a580ef14a6447c51640c9877e00aa046c02b077e023205ec06900560ca41918f6d076502360348307093a017c015806f03520ca401a8693054501be03481a900560ca40ba8cdb08722e0c0da875d0dc201bc5a583bf14ca24cc176805c80df00ac194832f02ea01a40d4809f238e03c2034c02b00d2059407d8293065210440da826700de1fc43ad87df067e0f1c1df83f317ae0a62037c069005603bc1e5816501f60a9419f4069809a05d422183f2809b0f1c01540319fd20d4c3cf402b805600c404680fb00d206944014031809a023407d802b00d200c41339033035a3f3c3da875f10da01bc09a80df21c210d449a406fa1ae2442034c02b088205d421f847908d601340cd893d00de011a026c02b08f601340ba8069188e00ac0d380311f9e053407d90c50bb2066c233884b1092162c42740698056069c018847b1f9e1ed43af8069011a3e6c07d408d809a223a034c02b034e00c423d8fcf0f6a1d7c04680bd041a03ec06480fb009a05d401581a7006211ec7e787b50ebe1eac3cd814d20663e6409a82df2282037c539849721c229b4034845107b209443fc8e8681933e6420840bd809a1312046c04d02ea) (ReplayFast.packedGroup 6 0x3f6c01b81c118c2357a035c00300d6016467981271f9a09a4026808d153e012429990f71ec21f2c39580719a4207ac0f28e6480d703340dc806b22763f74184406b819a06e408280651f4e19bc03a829680cb0e3c7cb81450086078a02cc0cd00b226641e3805913320594004899680b3033462382188063431421a847908f6260a002c065061a0e0487e851f20d60014803852d002e08046e54005988e0e0428f8065093e016401880cd1fba0b6c03c83750a8e072c1a98e53000a001c0cd90fd01c214148038037077a0d6403580710d260c543ac875d0e121bcc0f682a500e625144a481d9062611e412840738bb24a4454240718a0a01ac186807101c23c34688846b082a43143458aa3033e2b1a038c98d086a260a035d21108c60fac035884104a249dc1528479129d01ae55f855080cb0d4c7298c470702417c0ad4061a302056a002c00521f900e601c800880b708441208a1322062a8a026c06d1c9201340f48ed11d9e3a4c0058e6e809b39347208e3b0016393a023c3f70a56082a017c09f00ba009c245804d035d0086139802a80130d5c00480470006036401086af22020efc0814021808e00240019169005e011c0048003049645a41ab8cdb004230a416591fe8043011c2218009036a0ca41ab802112a1011e001804706ae336c066824d0afa02e2023c009036a0ca41ab804700e2440402d844b04a5016e00481b5008e101c1ab832900e2440401582ef0886031c1ed81b300be0fec3894047801201ac004832906ae336c2b591010b8a1012010c6af077e036400181028013110c004401f805600648ee86a706090076001812680130f5400483db0039002600f800906ae07740838021008e037c2178c5509fe19fc2f48076808f10fc562402186ae336c02e401f841a00260668043018e002400f8303064a06cc135805f0346024c05a86db1e863edc3d784ab014e197c92484ed0576073417f401f818e10fc2118a270642262c2a6805f0346161c8488aa10d1e0c745a34009818e002400ec43f0605002621f846b0846289c190898b0a9a068c848868f168e1c0c3178e56800f001c00e802100ca0024023843f08da10d482a87ab0f36016c00f812512be2b3c06e8f84803f11b482a87ad1f6a1eac3cd8789086a06ac1fe806112c62bbc099801f0c4215ec556802b058607d2030d0e110f20bd41eb833719762b947c2896080b7001c00e802100ca0024023846d20aa1eac3cd8789086a10fc16c805b0c522aa455682f50101016e1eb90e100a62b3a023c44903560ff4237843f086a027c16490e110f20bd41eb8337075212ac04a87ab0f5e0ebc7a181331f220e6402d824e8013001c00e81ab00ca0ff4010804705ca0b4c10b833d087e11e421a809f05920bd41d484ab0f5e3d0c7c8805b049e00241cc4047800e01940238061003a06ac1fe8021087e11e421a84ab0f561e2409f8ad1077a020a030c13f15ed011e003801d035601941fe802100c225ac21f847b086a011c2558aef077a1eac43c80e315c90186003801d00ca008403087ab0f5a1e247da843500e60ef4041809112c201fc4b14091886a01843d68fb50f561e2400f91410101020e56e8ae700ff01fc65d401f88f206ac173801e8103129c556807f866e21e2039c479087e06ac568895f22820ad4554801f8c46007c207905c80c311e482a401d800e007421a8198803b00840038061087e0c0403280bf07fa007417a8879064e0cdc156854b08f201cc09f81d703fe3f3c80987ab01361e241d58f590426032a030c08103fe01fc030808180ca02fc3108449055a001c0108a3507ae4384259406180a607fa022c02f005500260b080d0800f00740a9800715a603241b2804508b600840cd8afd0d1e491450d8b9515be017c289847f086e2ba443c833700120184557840f0816007c3be836c80c3011400e802102a6001c569819b15fa11fc064836508b61a3c9228a1b172a2b7c02f8513029a0cdc0048aaf241204c431191c30c96201c3bd840d06d900266c580df240d001e00e802100c200741de80450042001c01582c306ca1a3c0a98adf0a96002407d8f51066e1f8c3ec887901221d4c574825720f6077c5789141155d0026161863d02a6116c1b285050c2a16d4004833716ca016c8f1928a80131414161801b0489001e1de8045003a03240038081151a0a840044081800e0204022801d077a020c01040918bc6204c0e590bd043a0d94347854b08b6054c1128f51070a1f8c3ec86e11f6e1d0c7c89069224e016c50d8aaf048a0c4411d80e48107178c57483650d1e2b7c2a581530036204c0938fdd020a410c12285050a46147c11280fb1ea20e1420d87e301da1d4c7c28af0800f020402282ef003a0ef456f845b06ca054c01080c9000e42e47c18337043a03ec65d8b650a0a07ac3c686150e6a168412f400788320204010801d02a60d941de8adf06ae17c40648a8d0542030400d84470f3221e40938769066e3cfc01c80fb000e4202040c247003a0d9434783bd15be011422d81530042032414e82bd0012438443c83d702e20cdc65d878b0f3a3e14578929505022aba004ca8d05f6054c1b2868f15be02542a5845b10ca218c574825701fe02040048aaf0106024439e873b0e721e440c087df030604cc097911b0ad2187c29e9098812303fc17d83650d1e)) (q (ReplayFast.packedGroup 6 0x4022832902d6059404f8247057600bc2ab82ef036e24644a1820d0d8a004200ac015000201141238019022a046c0138039017200dc01e4027803200040228247053a00a401980190236011412381fb01c200040138fcd006e034c20e80cd058e17440874029848e038414e83291b860494013800700ae1d6439a80bd04c1009e1238dc3053a471c1308735000e1d6402b4019800201142be8019004e002425282bd216202e401d802c804f0ca40048035000e0bac8ff401980020114123829d0032001c013819b0051009e7f180268067066c00380299b86013a013c247004e3ff4107803280330114000857d048e0a7419481bb1b86049402e8029000e112c15e831f08d63f8c858812300324a8416a85a1142a05b414680831381013e02b87590e6a049471f88030b5e48744b9402d9e7e056a013c0071b86049402e848f0bb2122a000c00300a6000200cc0d70b3500060008319003201141238078803300041628001009e0204022802307060c6c18c824721620aec00681230a822c4c144820d005a00641a082c11826100200cc019004e0674044825b23b607a46824027804e07a47218e5a80030204066802300020e0c0308fcd1f9200dc25c8059105e01cc5dd405980c23f3407080230706020400080cd000e0114123829d058e016408a806a80c3008c1c18081008a091c03e8060810700a420690ae80fb000406690b102b621442ac882f1fb21dbc271800f06920d52030c023019a011412382c721623f8c0828493010e07dc03e903880b30a740228081019a020c194804f000e091c23591dd1006255c3188060809f0114123804f0632016403cc20d00f10166022804f06360c640118247058a00342a08b13161e091c1a0870a809f013c0668081008a045401180011f9a3f2401b838309720164417849500e7042c7bf405981c203340038247053a0b1c02c806b80d6015c10e825c80b3033414e80830652196491685a100b201ca041c007048e0bac17491f7084e113425a85111b1646344be404f819a020402282472162214404180850c16008c0ad876f09c60e0c33c800f07f2013a043c2db0cf2056a042c5a11fc6011412384710b8a01ce14e800703ae062c3ac8735048e43647fe8887043a097c1f291f500e60b72041c0230e1502060118081008a091c1c1808b0105020601183831e7e3e5c0118383208a32b410480c5008a091c040846b053a001c4018085010e182c1664087833647148ae92a0810b008c022824708e23f8c16a89572542100424d83408103008c1c18f3f1f2e008c1c18f3f057a008c1c190450116140402282470102020e01b811b0515020601183830e16091c3f2859118521d8203fd04502ad01ce34a80f080d7124c05283e880d3105c002842880cf0b1400440598322056a02bc30f22ee090a020c0cd0012028201fc20d002100b6066801780860f1c1ab801102f60164016869b00e600fc1bd89271046208448981ab188e031c00b8915129a0c2a00bc5d303561534049869b05fa188c0ef833b04ee0a5409c86db0e42142c2838749084a005c05a403f878e0164039802d0022311c0d3817b0d36153402182fd018e01ac021803f034e05ec2a683570126015c23e90ff00d2159c65f8fa90f5614ec043804100ce3edc36391b70405015e0bd8093037e069c34d854d06ae0bf441e89bd0ba6074c0e8807f0f561ebc7db874300ae3d0c3ef820305e2109405a91390a1605a203fc17b129a415201fc1a702f615341ab807f012613b438f87231f6e1ce43d886e10fb243fc21280b51f8e17fc2f9883d107626f40428087050a00fc07c407f82f61a6c2a682fd00d7096413c837d0ba601ac3d581df00ae0dc43109141013901ce0168011008606e415d807f188e3e9c063866f1d6e072c7f690f500e6020421e8386810305ec2a684ed0e461ec487f843d13e501fe15d806480e710f448e402d802227fc01682bb00ca041415d817b0d1e0a3c0498043124215340dc82fd030e3e9c4e1866f01660a5c0e5821d0bea4374893402d851e05ec4ff804312421a3c0d180930a9a06e44db802d057e01fc4fa914113863b24098807280ff05ec347828f0346024c2a68621026601ce5a0801b1f6227b2016c9b7051e05ec4ff80431242024c2a6802b22b600b462380c700e618844fa9295025644aa039c5d302f627fc347854d05fa015c4008ff92282247a016c02b136e05ec4ff868f051e068c4e18ec922c200b487980fd13d9016602183c72492415c15d8059124201cc4fa862f09121c0a039c28f034626dc015893b1386036c353406b9f9e05ea02cc19b0431005e15b8fd28023033402c80430372004425282bf001200ac00b8073023a01ac03cc02301320a6c20e406b944224ac035805d05de04941948441143d01ce0088023019a004403984a5002e01de4268329057e298c321831b00062e3416684e3001a003c33c8e2d099101ce0668011057e00ac15d807302e2008c0a840738046202a035ca210a22027a00bc0030022129420b8353061a03340dc8017216200341b540178022033415f9006802303340dc8043249201ac186835300e6311c88084171f4e19b40018223024e3ecc0088017201e0e4c1f8407586a601bc7a4901f02cd01ce066806b00e6311c2514073836201ae03580cd0372151400d81270252) (ReplayFast.packedGroup 5 0xb8449f40178006002481e80290069003e00080030012087c2be91ff033600140738ccf129a450406f800d892e438402a80f6801706ec3558d69254e0ccc15c8058800b000c006800100c6087c7a690b100210006000838100020d4c007800500860002002c0050002002c007802303723ec4034830d044e0e741a1400f801600040348005001600040dc895d1f4e19b403a400580020e04000800b000a0b5c007804307ea087c5f0802c801f002c000800505ae0fd40ad821f00cd002e0058c470002002c0228c3b05a23d3418683f506360c6401f83bd0062014c0a8400b80020e040008f4d0002134400080451876003c00582d1061a0af48588fe300b6021c03592a08017000485882d707ea056a000c0030002002c00c801b0372417c0678fdd170a00dc02883470705002e00c8021003600043898019060e06e4017803f002e3e9c337801d102600a4026804900e2023454f864509aa002c5ee87d50ea20bcc02081cd1c8a07ac68d401d803600040dc8fa70cde00fc00c802900763f7401c401b8036003430a8fcd001a007202dcb851b95005e0fe8016808f091c0fe8064808307f402d4011808e0042015c041005501ae12381348097012c015406780223324015406180f600aa02cc4570021015e12384b480ab09340084053848e0a22028c2470381013e118802a8087091c803403d848e26ca01dcd45005500e60fe8308806b4a2c0154033848e1132018c1fd086500be82b802a805b082c008402984d200aa013c1c50055008e079802a803f364c0128d931cd6017475a8eaf21ee133c8be401b803e000c1c1800d1fba417c093857300a2006c00380151f9a00ac13480eb05aa009c1a3807f00aa056c4a0898923ba11ec8628007032a333a00fc00d00063f74093857300a2006c7ed826905aa0f1c7ed82691f9a001c272836f07420e6c32c843b1abe4754074842d131245fc018401b803e003400d80e7024e008c2b9853501ea035437a40239fb6007e00f81c5001a006c0668cc901ce049c7ee838301d63f34134834705aa01fc0114027a2d20ccc1e28b1302b5007e006801b1fba006407381c71f9a09a416a83c7003d008e0ad804d23ba333c0bb401f80363f741d0839b0cb210ec8bf816e8033003400d8126802b04ec003400d800600340338014801b00340218014801b005400c819b0652000418d800d022a3f347e48d830ba212f480c842f03b9003600a8045057600640cd80230002027c18d800d00ee066c1948247003e44342014019802a0b1400a884d002a01140008023048e0064013803703f203d482080b0804f05ac00692a1048e15842ab4019802a))) (q (q (ReplayFast.packedGroup 3 0x364c75a8e6b003e3abc2828043015e023a006c00300da009487b87170dae1dac0568ec10742463c766400b8006001400080e700162e14007801300120054924803f0e26011c006803d055e224a009c19b188e001c155805723fe0d2c077829e801f137c1a984290a5630ec02184f300de004c61f400b800a0004005854500550036024822b00b9002e0068027000600140738001188e066c003821f00ce0044007800b0695003e09282a5009243a402782b4801b000c0028001001200340258034801b00040018009188e087c2be800500ce00448ff80070336039c00782a5002e00648a080df047e003200cca8705da) (ReplayFast.packedGroup 2 0x15f400f82b505da08540af848b20d9003e001800501ce002c03680010336311c10f800f024a004c033857d0022007c15a8fdd00c1003e62380070336000c00280e7001601b40008015170a003c8ff805700be00ca00acc47043e002c00180050002019c2be8011204d004e5c2800300da001c10f82f705d6)) (q (ReplayFast.packedGroup 1 0x14073800b00da001c10f8011065215f400f800d09163264247400d9d9e36640068e6e8023087c003800f0012000466d8003000a039c005806d024a) (ReplayFast.packedGroup 0 0x400285450002003c0048cdb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25633 : (runProg 6 (evenMask 217) (s25633,get4 s25633 0) p25633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s25633 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1142,(R Z5310 u84 84),Z1142,Z1142⟩,⟨(R u42 Z2145 42),Z6255,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3093,(R Z7118 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z238 65),Z4579,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1356,Z5587,Z1356,Z1356⟩,⟨(R Z2372 u38 38),(R (R Z6526 u94 94) u118 118),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3258 127),(R Z7452 u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4865,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5751,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6730 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R Z7739 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z739 15),Z5181,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1863 104),(R Z6032 u70 70),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2926 49),(R Z6900 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3663⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4121 u84 84),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1239,Z5471,Z1239,Z1239⟩,⟨Z2204,(R Z6314 u85 85),Z2204,Z2204⟩,⟨(R u63 Z3127 63),(R Z7143 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4751 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1396,Z5648,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6562 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7595 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z5069 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5784,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,Z6778,Z2684,Z2684⟩,⟨Z3540,Z7839,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z757 79),(R Z5224 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6080 u70 70),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2965,(R (R Z6991 u70 70) u94 94),Z2965,Z2965⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4356,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1285 u81 81),Z5531,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6414,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3190,Z7320,Z3190,Z3190⟩⟩,⟨⟨(R u1 Z414 1),(R Z4779 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1433,Z5696,Z1433,Z1433⟩,⟨(R u113 Z2530 113),Z6615,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,Z7649,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),Z5116,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1789,Z5868,Z1789,Z1789⟩,⟨(R (R Z2776 u22 22) u38 38),Z6828,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3587⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5248 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6120,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z3012 u106 106),Z7055,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3774⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4536,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1314 u18 18),Z5563,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2342,Z6482,Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z7369,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z459,Z4827,Z459,Z459⟩,⟨Z1504,Z5729,Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R Z6702 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,(R Z7696 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z695,Z5140,Z695,Z695⟩,⟨(R u44 Z1827 44),Z5991,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2860,Z6853,Z2860,Z2860⟩,Z3620⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5275 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2099,Z6148,Z2099,Z2099⟩,⟨(R u127 Z3050 127),Z7095,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1162 88),Z5427,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z6282,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3108,(R Z7124 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4636,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1370,Z5598,Z1370,Z1370⟩,⟨(R u102 Z2382 102),Z6534,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),(R Z7485 u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4892,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1618,Z5765,Z1618,Z1618⟩,⟨Z2654,(R Z6737 u94 94),Z2654,Z2654⟩,⟨Z3510,Z7763,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z744 79),Z5186,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1893 u38 38),(R (R Z6044 u70 70) u85 85),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6928 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1256,Z5506,Z1256,Z1256⟩,⟨Z2235,(R Z6336 u85 85),Z2235,Z2235⟩,⟨(R u63 Z3140 63),Z7151,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4757,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1403,Z5653,Z1403,Z1403⟩,⟨Z2454,Z6567,Z2454,Z2454⟩,⟨(R u127 Z3295 127),Z7629,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z5090,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5788,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2697 u84 84),(R Z6784 u85 85),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3557,(R Z7851 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z766 15),(R Z5232 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1990,(R (R Z6094 u70 70) u118 118),Z1990,Z1990⟩,⟨Z2978,(R Z6997 u70 70),Z2978,Z2978⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4417,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1289,Z5538,Z1289,Z1289⟩,⟨Z2295,Z6438,Z2295,Z2295⟩,⟨Z3197,(R Z7332 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z423 1),(R Z4783 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1447,Z5706,Z1447,Z1447⟩,⟨(R u113 Z2537 113),Z6628,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z7674,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),Z5123,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1799,Z5872,Z1799,Z1799⟩,⟨Z2806,(R Z6833 u94 94),Z2806,Z2806⟩,Z3596⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5257 u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z6126 u94 94),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R Z3016 u106 106),Z7064,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3800⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4541,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u82 Z1322 82),Z5574,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2347,Z6490,Z2347,Z2347⟩,⟨(R u63 Z3244 63),(R Z7422 u85 85),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z486 76),Z4839,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1512,Z5739,Z1512,Z1512⟩,⟨(R u49 Z2597 49),Z6708,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R Z7719 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R Z719 u70 70),Z5146,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R (R Z2884 u24 24) u40 40),Z6873,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3637⟩,⟨⟨Z980,(R Z5290 u84 84),Z980,Z980⟩,⟨(R Z2131 u106 106),Z6159,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),Z7099,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5431,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u42 Z2153 42),Z6291,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3119,Z7128,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z305 15),Z4688,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1381,Z5606,Z1381,Z1381⟩,⟨(R u102 Z2389 102),Z6540,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3267 63),Z7568,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5059 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),Z5776,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2665,Z6744,Z2665,Z2665⟩,⟨Z3519,Z7767,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z748 79),Z5191,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1900 102),(R (R Z6058 u70 70) u94 94),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2946 113),(R Z6970 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4215 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1262,Z5517,Z1262,Z1262⟩,⟨(R Z2240 u108 108),(R Z6347 u85 85),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),(R Z7168 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z364,Z4766,Z364,Z364⟩,⟨Z1412,Z5660,Z1412,Z1412⟩,⟨(R u49 Z2511 49),Z6590,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3316,(R Z7639 u94 94),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z621 15),Z5105,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6817,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3563⟩,⟨⟨(R u79 Z786 79),(R Z5236 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2004 104),(R Z6099 u70 70),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2987,(R Z7006 u70 70),Z2987,Z2987⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4432,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1295,Z5543,Z1295,Z1295⟩,⟨Z2317,Z6447,Z2317,Z2317⟩,⟨Z3215,(R Z7343 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z437 65),Z4816,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,Z5712,Z1471,Z1471⟩,⟨(R u49 Z2543 49),Z6670,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,Z7686,Z3372,Z3372⟩⟩,⟨⟨Z682,Z5127,Z682,Z682⟩,⟨Z1814,Z5959,Z1814,Z1814⟩,⟨(R u63 Z2826 63),(R Z6838 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3604⟩,⟨⟨Z934,(R Z5264 u84 84),Z934,Z934⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6131,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z3024 63),(R (R Z7071 u85 85) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3814⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4547,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u82 Z1329 82),Z5579,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2352,(R Z6495 u94 94),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R (R Z7434 u85 85) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4851,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1525 u22 22),Z5743,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2621 113),(R Z6713 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,(R (R Z7728 u94 94) u118 118),Z3455,Z3455⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5152,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1847,(R Z6022 u118 118),Z1847,Z1847⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6882,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3644⟩,⟨⟨(R Z995 u24 24),(R Z5301 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z6164 u118 118),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨Z3071,Z7106,Z3071,Z3071⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5453,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2189,(R (R Z6306 u85 85) u94 94),Z2189,Z2189⟩,⟨(R Z3123 u108 108),(R Z7135 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z318 15),Z4712,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1392,Z5616,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6556,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7582 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z5063 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u88 Z1649 88),Z5780,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2670,(R Z6764 u85 85),Z2670,Z2670⟩,⟨Z3525,(R Z7794 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z752 79),(R Z5218 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,(R Z6063 u70 70),Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z6979 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4247 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1268,Z5522,Z1268,Z1268⟩,⟨(R u44 (R u42 Z2245 42) 44),(R Z6408 u94 94),(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3165 127),(R Z7172 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4772 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1424,Z5668,Z1424,Z1424⟩,⟨(R u113 Z2525 113),Z6599,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z7643,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),Z5112,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1770,Z5858,Z1770,Z1770⟩,⟨(R (R Z2750 u85 85) u118 118),Z6823,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3575⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5244 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z2013 104),(R Z6111 u85 85),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3002,(R (R Z7032 u70 70) u118 118),Z3002,Z3002⟩,Z3767⟩⟩,⟨⟨⟨Z139,Z4492,Z139,Z139⟩,⟨Z1304,Z5549,Z1304,Z1304⟩,⟨Z2327,Z6454,Z2327,Z2327⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7351 u94 94) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4823,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1496 u94 94),Z5716,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6695 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z7691 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z689,Z5135,Z689,Z689⟩,⟨(R u44 Z1820 44),Z5981,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u127 Z2850 127),Z6845,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3616⟩,⟨⟨Z961,(R Z5271 u84 84),Z961,Z961⟩,⟨(R u42 Z2084 42),Z6139,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3036 63),(R Z7078 u85 85),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4568,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1343,Z5583,Z1343,Z1343⟩,⟨(R u42 Z2360 42),(R Z6512 u94 94),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3254 127),(R Z7444 u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4856,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5747,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6721 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,(R (R Z7732 u94 94) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),Z5156,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1854,Z6027,Z1854,Z1854⟩,⟨Z2912,(R Z6889 u70 70),Z2912,Z2912⟩,Z3651⟩,⟨⟨(R Z1046 u22 22),(R Z5305 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2141 42),Z6242,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3086,Z7114,Z3086,Z3086⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1153 u24 24),(R Z5311 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2146 42),Z6256,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3099,(R Z7119 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4584,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1364,Z5588,Z1364,Z1364⟩,⟨(R u102 Z2376 102),(R Z6529 u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3259 127),(R Z7458 u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4866,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5752,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z6733 u85 85),Z2645,Z2645⟩,⟨Z3501,Z7755,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z741 15),Z5182,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1868 u108 108),(R Z6038 u70 70),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2927 49),(R Z6920 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3665⟩⟩,⟨⟨⟨Z35,(R Z4123 u84 84),Z35,Z35⟩,⟨Z1242,Z5472,Z1242,Z1242⟩,⟨Z2205,(R Z6318 u85 85),Z2205,Z2205⟩,⟨(R u63 Z3128 63),Z7144,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4754,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1398,Z5649,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6563 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z7596,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z5070 u84 84),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5785,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2687,(R Z6781 u85 85),Z2687,Z2687⟩,⟨Z3542,Z7841,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),(R Z5225 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z6087 u70 70),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u42 Z2971 42),(R Z6992 u70 70),(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4384,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1286 u81 81),Z5532,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u44 (R u42 Z2256 42) 44),Z6428,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3194,(R Z7321 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z415 1),(R Z4780 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1436 76),Z5701,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2531 113),Z6616,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z7650 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),Z5117,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1791,Z5869,Z1791,Z1791⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6829 u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5254 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6122,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3013,Z7056,Z3013,Z3013⟩,Z3793⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4537,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u82 Z1316 82),Z5564,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2343,(R Z6486 u118 118),Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R Z7395 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u42 Z466 42),Z4836,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1506,Z5730,Z1506,Z1506⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6703 u118 118),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3399,(R Z7702 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z704,Z5142,Z704,Z704⟩,⟨Z1828,Z5992,Z1828,Z1828⟩,⟨Z2870,(R Z6854 u118 118),Z2870,Z2870⟩,Z3632⟩,⟨⟨(R Z969 u81 81),(R Z5276 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2122,Z6155,Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R Z7096 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1181 u85 85),Z5428,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z6286 u118 118),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3110,(R Z7125 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4676,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1371,Z5600,Z1371,Z1371⟩,⟨(R u102 Z2383 102),Z6535,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3264,(R Z7487 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z551 79),Z4894,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1619,Z5767,Z1619,Z1619⟩,⟨Z2658,Z6738,Z2658,Z2658⟩,⟨Z3512,(R Z7764 u118 118),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z745 79),Z5188,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),(R Z6050 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2935,(R Z6929 u70 70),Z2935,Z2935⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4168,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1257,Z5510,Z1257,Z1257⟩,⟨(R Z2236 u108 108),(R Z6338 u85 85),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),Z7159,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z349,Z4758,Z349,Z349⟩,⟨Z1405,Z5655,Z1405,Z1405⟩,⟨(R Z2478 u40 40),Z6568,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3296 127),Z7631,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z5092,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5824,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2698 u84 84),(R Z6790 u85 85),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3559,(R Z7852 u118 118),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z767 15),(R Z5233 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1998 u40 40),(R (R Z6095 u70 70) u118 118),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u42 Z2981 42),(R Z6998 u70 70),(R u42 Z2981 42),(R u42 Z2981 42)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4419,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1291,Z5539,Z1291,Z1291⟩,⟨Z2300,(R Z6442 u118 118),Z2300,Z2300⟩,⟨Z3200,Z7333,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),Z4811,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,Z5707,Z1452,Z1452⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6660,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3353,Z7677,Z3353,Z3353⟩⟩,⟨⟨Z669,Z5124,Z669,Z669⟩,⟨Z1809,Z5915,Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R Z6835 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3598⟩,⟨⟨Z917,(R Z5258 u84 84),Z917,Z917⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6127 u94 94),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z3017 u106 106),Z7067,(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3810⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4543,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u82 Z1323 82),Z5575,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2348,Z6491,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R Z7423 u85 85) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z488 76),Z4847,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1513,Z5740,Z1513,Z1513⟩,⟨(R u49 Z2598 49),(R Z6710 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R (R Z7721 u94 94) u118 118),Z3420,Z3420⟩⟩,⟨⟨(R Z720 u94 94),Z5147,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u44 Z1838 44),Z6015,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6878,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3639⟩,⟨⟨Z990,(R Z5291 u84 84),Z990,Z990⟩,⟨(R Z2133 u106 106),Z6160,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),Z7103,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1216 88),Z5442,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u42 Z2154 42),Z6292,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3120 u108 108),Z7131,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4692,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1388,Z5607,Z1388,Z1388⟩,⟨Z2390,Z6546,Z2390,Z2390⟩,⟨(R u63 Z3268 63),Z7575,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5060 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1629,Z5777,Z1629,Z1629⟩,⟨Z2666,Z6745,Z2666,Z2666⟩,⟨Z3521,(R Z7768 u118 118),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),Z5192,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1901 102),(R (R Z6059 u70 70) u94 94),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2947 113),(R (R Z6971 u70 70) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4232 u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1264,Z5518,Z1264,Z1264⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z7169,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4767,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1420 u12 12),Z5661,(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u49 Z2518 49),Z6592,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,(R Z7640 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z622 15),Z5107,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1735 u38 38),Z5855,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2707 49),Z6819,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3564⟩,⟨⟨(R u79 Z787 79),(R Z5237 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2007 104),(R Z6100 u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2992,(R Z7015 u70 70),Z2992,Z2992⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4448,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1298,Z5545,Z1298,Z1298⟩,⟨Z2318,Z6448,Z2318,Z2318⟩,⟨(R Z3224 u118 118),(R Z7344 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4818,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,Z5713,Z1492,Z1492⟩,⟨(R u49 Z2544 49),Z6672,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R Z7687 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z683,Z5128,Z683,Z683⟩,⟨Z1815,Z5960,Z1815,Z1815⟩,⟨(R u127 Z2834 127),Z6839,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3613⟩,⟨⟨Z935,(R Z5265 u84 84),Z935,Z935⟩,⟨(R u104 Z2073 104),Z6132,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u63 Z3025 63),(R Z7072 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3816⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4548,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u82 Z1334 82),Z5580,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u42 Z2354 42),(R Z6496 u94 94),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3251 127),(R (R Z7436 u85 85) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4853,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1526 u22 22),Z5744,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2622 113),(R Z6715 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R Z7729 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z727 15),Z5153,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1848,(R Z6023 u118 118),Z1848,Z1848⟩,⟨(R u88 Z2903 88),(R Z6883 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3645⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z5302 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z6166,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u44 Z3079 44),(R Z7107 u94 94),(R u44 Z3079 44),(R u44 Z3079 44)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5460,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u44 Z2191 44),(R Z6310 u85 85),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3124,Z7136,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),Z4716,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1393,Z5630,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6558,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7585 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z5065 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u88 Z1650 88),Z5781,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2671,Z6766,Z2671,Z2671⟩,⟨Z3536,(R Z7796 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z753 79),(R Z5220 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6064 u70 70),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2956 113),(R (R Z6982 u70 70) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4249 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1274,Z5528,Z1274,Z1274⟩,⟨(R u44 Z2247 44),Z6410,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 Z3166 127),(R Z7295 u85 85),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4773 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u76 Z1426 76),Z5669,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2526 113),Z6600,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,Z7644,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z646 79),Z5113,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1786,Z5863,Z1786,Z1786⟩,⟨Z2755,Z6825,Z2755,Z2755⟩,Z3577⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5245 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2029,(R Z6112 u85 85),Z2029,Z2029⟩,⟨Z3004,(R Z7033 u70 70),Z3004,Z3004⟩,Z3769⟩⟩,⟨⟨⟨Z141,Z4516,Z141,Z141⟩,⟨Z1307,Z5550,Z1307,Z1307⟩,⟨Z2328,Z6455,Z2328,Z2328⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7352 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4824,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5726,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2569 113),(R Z6696 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,(R Z7693 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z690,Z5136,Z690,Z690⟩,⟨Z1821,Z5982,Z1821,Z1821⟩,⟨(R u127 Z2852 127),(R Z6846 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3617⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5272 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u42 Z2086 42),Z6140,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3037 63),(R Z7079 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4572,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1344,Z5584,Z1344,Z1344⟩,⟨(R u42 Z2361 42),(R Z6519 u94 94),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3255 127),(R Z7445 u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4857,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5748,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6722 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,Z7733,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z731 15),Z5168,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1856 104),Z6028,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2914 49),(R (R Z6890 u70 70) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3654⟩,⟨⟨(R Z1048 u22 22),(R Z5307 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2142 42),Z6246,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u44 Z3087 44),Z7115,(R u44 Z3087 44),(R u44 Z3087 44)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1154 u24 24),(R Z5312 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z6272,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3101,(R Z7120 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z249,Z4588,Z249,Z249⟩,⟨Z1366,Z5594,Z1366,Z1366⟩,⟨Z2377,(R Z6531 u94 94),Z2377,Z2377⟩,⟨(R u127 Z3260 127),(R Z7467 u85 85),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4867,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5763,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z6735,Z2647,Z2647⟩,⟨Z3505,(R Z7757 u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),Z5183,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z6040 u70 70),Z1871,Z1871⟩,⟨(R u49 Z2929 49),(R (R Z6921 u70 70) u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4135,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1248,Z5486,Z1248,Z1248⟩,⟨Z2209,(R Z6328 u85 85),Z2209,Z2209⟩,⟨(R u63 Z3136 63),Z7149,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4755,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1399,Z5650,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6564 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z7604,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5071 u84 84),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5786,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),(R (R Z6782 u85 85) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3543,(R Z7842 u118 118),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z761 15),(R Z5227 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R Z6088 u70 70),Z1977,Z1977⟩,⟨(R u42 Z2975 42),(R Z6993 u70 70),(R u42 Z2975 42),(R u42 Z2975 42)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4400,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1287 u81 81),Z5534,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2259 44),Z6434,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3195,Z7329,Z3195,Z3195⟩⟩,⟨⟨(R u1 Z420 1),(R Z4781 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1439 76),Z5703,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2532 113),(R Z6624 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,Z7651,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),Z5119,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,Z5870,Z1796,Z1796⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6830 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3591⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z5255 u84 84),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u104 Z2061 104),Z6124,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3014 u106 106),(R Z7057 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3794⟩⟩,⟨⟨⟨Z164,Z4539,Z164,Z164⟩,⟨Z1317,Z5565,Z1317,Z1317⟩,⟨Z2344,(R Z6487 u118 118),Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z7396,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4837,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1507,Z5731,Z1507,Z1507⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6706,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3403,(R Z7704 u94 94),Z3403,Z3403⟩⟩,⟨⟨Z710,Z5144,Z710,Z710⟩,⟨(R u44 Z1832 44),Z5994,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6862,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3633⟩,⟨⟨Z978,(R Z5288 u84 84),Z978,Z978⟩,⟨Z2128,Z6156,Z2128,Z2128⟩,⟨(R u127 Z3056 127),Z7097,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5429,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z6288 u118 118),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3112,(R (R Z7126 u94 94) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4680,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1375,Z5604,Z1375,Z1375⟩,⟨Z2384,Z6536,Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R (R Z7488 u85 85) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4899,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1622,Z5774,Z1622,Z1622⟩,⟨Z2660,Z6739,Z2660,Z2660⟩,⟨Z3514,Z7765,Z3514,Z3514⟩⟩,⟨⟨(R u79 Z746 79),Z5189,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),(R Z6052 u70 70),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2940 113),(R (R Z6945 u70 70) u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4176,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1259,Z5511,Z1259,Z1259⟩,⟨(R Z2237 u108 108),(R (R Z6342 u85 85) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),Z7162,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z353,Z4764,Z353,Z353⟩,⟨Z1407,Z5657,Z1407,Z1407⟩,⟨(R Z2503 u108 108),Z6580,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3297 127),(R Z7632 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z618,Z5103,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5826,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2699 u84 84),Z6806,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3560⟩,⟨⟨(R u15 Z768 15),(R Z5234 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2001 u40 40),(R (R Z6096 u70 70) u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u42 Z2982 42),(R (R Z6999 u70 70) u118 118),(R u42 Z2982 42),(R u42 Z2982 42)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4420,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1292,Z5540,Z1292,Z1292⟩,⟨Z2315,(R Z6444 u118 118),Z2315,Z2315⟩,⟨Z3201,(R Z7341 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z429,Z4813,Z429,Z429⟩,⟨Z1455,Z5709,Z1455,Z1455⟩,⟨Z2541,Z6664,Z2541,Z2541⟩,⟨Z3357,Z7682,Z3357,Z3357⟩⟩,⟨⟨Z671,Z5125,Z671,Z671⟩,⟨Z1812,(R Z5954 u70 70),Z1812,Z1812⟩,⟨(R u63 Z2815 63),(R Z6836 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3602⟩,⟨⟨Z922,(R Z5260 u84 84),Z922,Z922⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6128 u94 94),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z3018,(R Z7069 u85 85),Z3018,Z3018⟩,Z3811⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4544,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1324,Z5576,Z1324,Z1324⟩,⟨(R u42 Z2349 42),Z6492,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3248 127),(R Z7424 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z491,Z4848,Z491,Z491⟩,⟨Z1516,Z5741,Z1516,Z1516⟩,⟨(R u49 Z2609 49),(R Z6711 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3451,(R Z7722 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z5149,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1841 u40 40),Z6016,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u104 Z2891 104),Z6880,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3641⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5299 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z2134 u106 106),(R Z6162 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),Z7104,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5443,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2155 42),(R Z6298 u85 85),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3121 u108 108),Z7133,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4696,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1389,Z5614,Z1389,Z1389⟩,⟨(R u102 Z2394 102),Z6548,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3269 63),Z7577,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5061 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1630 u24 24),Z5778,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2667,(R Z6746 u118 118),Z2667,Z2667⟩,⟨Z3522,Z7770,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z750 79),(R Z5210 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1906 102),(R (R Z6060 u70 70) u94 94),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2952 113),(R Z6972 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4240 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1265,Z5519,Z1265,Z1265⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6404,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3163 127),(R Z7170 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4770 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1421,Z5662,Z1421,Z1421⟩,⟨(R u49 Z2522 49),(R Z6595 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3318,(R (R Z7641 u94 94) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z630 15),Z5109,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1762 u106 106),Z5856,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2719 49),Z6820,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3566⟩,⟨⟨(R u79 Z788 79),(R Z5239 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2009 104),Z6106,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2995,(R Z7026 u70 70),Z2995,Z2995⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4456,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1300,Z5547,Z1300,Z1300⟩,⟨Z2319,(R Z6450 u94 94),Z2319,Z2319⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7347 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4820,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5714,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2546 49),Z6690,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3376,(R Z7688 u94 94),Z3376,Z3376⟩⟩,⟨⟨Z685,Z5130,Z685,Z685⟩,⟨Z1817,(R Z5970 u85 85),Z1817,Z1817⟩,⟨(R u127 Z2837 127),Z6842,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3614⟩,⟨⟨Z941,(R Z5266 u84 84),Z941,Z941⟩,⟨(R u104 Z2081 104),Z6135,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3030 63),(R Z7073 u85 85),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3817⟩⟩,⟨⟨⟨Z194,Z4552,Z194,Z194⟩,⟨(R Z1337 u94 94),Z5581,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2355 42),(R Z6498 u94 94),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3252 127),(R (R Z7441 u85 85) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4854,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1553,Z5745,Z1553,Z1553⟩,⟨(R u113 Z2623 113),(R Z6719 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R (R Z7730 u94 94) u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z728 15),Z5154,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z1850 104),(R Z6024 u118 118),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6886 u70 70) u85 85),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3647⟩,⟨⟨Z1038,(R Z5303 u84 84),Z1038,Z1038⟩,⟨(R u44 (R u42 Z2139 42) 44),Z6168,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨Z3082,Z7108,Z3082,Z3082⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4028,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1235,Z5462,Z1235,Z1235⟩,⟨(R u44 Z2197 44),(R Z6311 u85 85),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3125 63),Z7137,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4720,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1394,Z5639,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6559,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7587 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5067 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1655 u94 94),Z5782,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2678,Z6767,Z2678,Z2678⟩,⟨Z3538,Z7816,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z754 79),(R Z5222 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6068 u70 70),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2958 113),(R (R Z6989 u70 70) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R Z4251 u84 84),Z88,Z88⟩,⟨(R Z1282 u81 81),Z5529,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u44 Z2248 44),Z6411,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3177,(R (R Z7296 u85 85) u94 94),Z3177,Z3177⟩⟩,⟨⟨Z406,(R Z4774 u84 84),Z406,Z406⟩,⟨(R u76 Z1430 76),Z5671,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2527 113),Z6607,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,Z7646,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),Z5114,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1787,Z5864,Z1787,Z1787⟩,⟨Z2764,Z6826,Z2764,Z2764⟩,Z3578⟩,⟨⟨(R u79 Z794 79),(R Z5246 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6118,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3006,(R Z7035 u70 70),Z3006,Z3006⟩,Z3771⟩⟩,⟨⟨⟨Z147,Z4524,Z147,Z147⟩,⟨(R Z1309 u18 18),Z5560,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2339,Z6456,Z2339,Z2339⟩,⟨(R u63 Z3232 63),(R Z7360 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4825,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,Z5727,Z1501,Z1501⟩,⟨(R u113 Z2570 113),Z6699,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3394,(R Z7694 u94 94),Z3394,Z3394⟩⟩,⟨⟨Z691,Z5137,Z691,Z691⟩,⟨Z1822,(R Z5986 u94 94),Z1822,Z1822⟩,⟨Z2855,Z6847,Z2855,Z2855⟩,Z3618⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5273 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u42 Z2090 42),Z6146,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3045 127),(R (R Z7080 u85 85) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4576,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1345,Z5585,Z1345,Z1345⟩,⟨Z2364,(R Z6521 u94 94),Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R Z7450 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4858,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5749,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6727 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,Z7737,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z732 15),Z5171,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1857 104),(R Z6030 u70 70),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2920 49),(R Z6893 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3660⟩,⟨⟨Z1129,(R Z5308 u84 84),Z1129,Z1129⟩,⟨(R u42 Z2143 42),(R Z6250 u94 94),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u44 Z3088 44),(R Z7116 u118 118),(R u44 Z3088 44),(R u44 Z3088 44)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1161 88),Z5421,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 (R u42 Z2148 42) 44),Z6280,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3106,(R Z7122 u94 94),Z3106,Z3106⟩⟩,⟨⟨Z258,Z4628,Z258,Z258⟩,⟨Z1369,Z5597,Z1369,Z1369⟩,⟨Z2378,(R Z6532 u94 94),Z2378,Z2378⟩,⟨(R u127 Z3261 127),(R Z7475 u85 85),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4890,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1606,Z5764,Z1606,Z1606⟩,⟨Z2652,Z6736,Z2652,Z2652⟩,⟨Z3506,Z7758,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z743 79),Z5185,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1892 u38 38),(R (R Z6042 u70 70) u85 85),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6922 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z5504,Z1254,Z1254⟩,⟨Z2229,(R Z6334 u85 85),Z2229,Z2229⟩,⟨(R u63 Z3137 63),(R Z7150 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4756,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1401,Z5651,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6566,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),Z7611,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z5072 u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5787,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u84 84),(R Z6783 u85 85),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3553,Z7850,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z762 15),(R Z5231 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,(R Z6090 u70 70),Z1989,Z1989⟩,⟨(R u42 Z2977 42),(R Z6995 u70 70),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4416,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1288,Z5536,Z1288,Z1288⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6436,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3196,Z7331,Z3196,Z3196⟩⟩,⟨⟨(R u1 Z421 1),(R Z4782 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1442 u84 84),Z5704,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2534 113),Z6627,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z7657,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),Z5121,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,Z5871,Z1798,Z1798⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6831 u94 94),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3595⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z5256 u84 84),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6125 u94 94),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z3015 u106 106),Z7058,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3799⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4540,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1318,Z5573,Z1318,Z1318⟩,⟨Z2345,(R Z6488 u118 118),Z2345,Z2345⟩,⟨(R u63 Z3241 63),(R Z7397 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4838,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1510,Z5738,Z1510,Z1510⟩,⟨Z2594,Z6707,Z2594,Z2594⟩,⟨Z3408,(R Z7711 u94 94),Z3408,Z3408⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z5145,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u44 Z1833 44),Z6000,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6871,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3635⟩,⟨⟨Z979,(R Z5289 u84 84),Z979,Z979⟩,⟨(R Z2130 u106 106),Z6158,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),Z7098,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5430,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u44 (R u42 Z2152 42) 44),Z6290,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R Z3118 u108 108),(R Z7127 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4684,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1376,Z5605,Z1376,Z1376⟩,⟨(R u102 Z2388 102),Z6539,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3266 63),(R Z7567 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4901,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1627 u24 24),Z5775,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2664,Z6742,Z2664,Z2664⟩,⟨Z3517,(R Z7766 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),Z5190,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1899 102),(R Z6054 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2943 113),(R Z6961 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4212 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1260,Z5513,Z1260,Z1260⟩,⟨(R Z2238 u108 108),(R Z6346 u85 85),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),Z7167,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z354,Z4765,Z354,Z354⟩,⟨Z1409,Z5659,Z1409,Z1409⟩,⟨(R u49 Z2510 49),Z6588,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),(R Z7633 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z620 15),Z5104,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5828,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),Z6808,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3561⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5235 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2002 u40 40),(R Z6098 u70 70),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u42 Z2984 42),(R Z7000 u70 70),(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4428,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1294,Z5541,Z1294,Z1294⟩,⟨Z2316,Z6446,Z2316,Z2316⟩,⟨Z3209,Z7342,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z434 65),Z4815,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,Z5711,Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R Z6668 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,(R Z7685 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z676,Z5126,Z676,Z676⟩,⟨Z1813,Z5958,Z1813,Z1813⟩,⟨(R u63 Z2824 63),(R (R Z6837 u94 94) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3603⟩,⟨⟨Z924,(R Z5262 u84 84),Z924,Z924⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6130,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z3019 63),(R Z7070 u85 85),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3813⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4545,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u82 Z1328 82),Z5577,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2351,(R Z6494 u94 94),Z2351,Z2351⟩,⟨(R u127 Z3249 127),(R Z7431 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4849,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1519,Z5742,Z1519,Z1519⟩,⟨(R u49 Z2610 49),(R Z6712 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3452,(R Z7727 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5151,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u104 Z1845 104),Z6018,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u88 Z2892 88),(R Z6881 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3642⟩,⟨⟨(R (R Z993 u18 18) u24 24),(R Z5300 u84 84),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2135,(R Z6163 u118 118),Z2135,Z2135⟩,⟨Z3068,(R Z7105 u118 118),Z3068,Z3068⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5444,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2156 42),(R Z6302 u85 85),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3122 u108 108),Z7134,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z315 15),Z4704,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1390,Z5615,Z1390,Z1390⟩,⟨(R Z2397 u106 106),Z6555,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3270 63),(R Z7578 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z5062 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1631 u24 24),Z5779,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2668,Z6747,Z2668,Z2668⟩,⟨Z3524,Z7791,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),(R Z5212 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1907 102),(R Z6062 u70 70),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2953 113),(R Z6978 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3727⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4245 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1267,Z5521,Z1267,Z1267⟩,⟨(R u44 (R u42 Z2244 42) 44),(R Z6406 u94 94),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3164 127),Z7171,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4771 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u76 Z1423 76),Z5664,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2524 49),(R Z6596 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R Z7642 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z634 15),Z5111,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,Z5857,Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6821,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3572⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5243 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z2010 104),(R Z6110 u85 85),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2998,(R Z7031 u70 70),Z2998,Z2998⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4472,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1301,Z5548,Z1301,Z1301⟩,⟨Z2326,(R Z6452 u94 94),Z2326,Z2326⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7349 u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4822,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5715,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2547 49),Z6692,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R Z7689 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z688,Z5134,Z688,Z688⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨(R u127 Z2847 127),Z6844,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3615⟩,⟨⟨Z960,(R Z5267 u84 84),Z960,Z960⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨(R u63 Z3031 63),(R Z7074 u85 85),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4560,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,Z5582,Z1341,Z1341⟩,⟨Z2358,(R Z6511 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R (R Z7443 u85 85) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z512,Z4855,Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5746,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R Z7731 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z729 15),Z5155,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u104 Z1851 104),Z6026,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6888 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3649⟩,⟨⟨(R Z1045 u22 22),(R Z5304 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z6234 u85 85),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u44 Z3085 44),Z7109,(R u44 Z3085 44),(R u44 Z3085 44)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1236,Z5469,Z1236,Z1236⟩,⟨(R u44 Z2198 44),(R Z6312 u85 85),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3126 63),Z7142,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4732,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1395,Z5641,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6560,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),Z7594,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z5068 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1659,Z5783,Z1659,Z1659⟩,⟨Z2681,(R Z6777 u118 118),Z2681,Z2681⟩,⟨Z3539,(R Z7817 u118 118),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z755 79),(R Z5223 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1955 102),(R Z6071 u70 70),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2961,(R (R (R Z6990 u70 70) u94 94) u118 118),Z2961,Z2961⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4328,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1283 u81 81),Z5530,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u44 (R u42 Z2253 42) 44),Z6412,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3188,(R Z7304 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z408 1),(R Z4778 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1432 76),Z5686,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2528 113),Z6608,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z7648,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),Z5115,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1788,Z5865,Z1788,Z1788⟩,⟨(R Z2774 u38 38),(R Z6827 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3579⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5247 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6119,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3009,(R (R Z7036 u70 70) u118 118),Z3009,Z3009⟩,Z3773⟩⟩,⟨⟨⟨Z160,Z4532,Z160,Z160⟩,⟨(R Z1310 u18 18),Z5562,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2340,Z6480,Z2340,Z2340⟩,⟨(R u63 Z3234 63),Z7361,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4826,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,Z5728,Z1503,Z1503⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6700,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3395,(R (R Z7695 u94 94) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z694,Z5138,Z694,Z694⟩,⟨(R u44 Z1826 44),Z5990,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2859,Z6852,Z2859,Z2859⟩,Z3619⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5274 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2095,Z6147,Z2095,Z2095⟩,⟨(R u127 Z3049 127),(R Z7081 u85 85),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4577,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1351,Z5586,Z1351,Z1351⟩,⟨(R u42 Z2367 42),(R Z6522 u94 94),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3257 127),(R (R Z7451 u85 85) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4864,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5750,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6728 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z7738,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),Z5179,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1860,(R Z6031 u70 70),Z1860,Z1860⟩,⟨(R u49 Z2921 49),(R (R Z6899 u70 70) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3661⟩,⟨⟨Z1141,(R Z5309 u84 84),Z1141,Z1141⟩,⟨(R u42 Z2144 42),Z6254,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u44 Z3091 44),Z7117,(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25633 ok25633)
