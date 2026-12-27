import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s29844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 8707755023276515573828) (lf 57349)) (node (lf 303139) (lf 102262098051088) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 105012755988492) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129856946281) (lf 1062968266563772504) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92919001325701) (lf 92369915805712) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745452171) (lf 1134990677303492632) (lf 11745452171) (lf 11745452171)) (node (lf 7852466197) (lf 1044916484390510612) (lf 7852466197) (lf 7852466197)) (node (lf 136905641238745) (lf 8117513223126915891208) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182728842672787832836) (lf 963877533915988008) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 963862685677174824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 105014769418282) (lf 8389402717) (lf 8389402717)) (node (lf 2105567) (lf 8707745989688981749780) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 10939531342) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 1116998268757999680) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 972885284470063172) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 8560262118987189125158) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3309923) (lf 9003056050843736145988) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 138546787385360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713357) (lf 891789698409218060) (lf 13624713357) (lf 13624713357)) (node (lf 9224480056519836713138) (lf 1099005867393450088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 119859854393360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15839232140) (lf 9150368772665060474908) (lf 15839232140) (lf 15839232140)) (node (lf 119311441748167) (lf 107764957872164) (lf 119311441748167) (lf 119311441748167)) (node (lf 114248065300118170422165562) (lf 882782497342423052) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 10268893319) (lf 878307492130979886) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 9297978763947629002798) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600517664) (lf 909832140035276850) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067521) (lf 972870983906312228) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386137229) (lf 10939662432) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151776) (lf 1117012562409160794) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 909835982755938374) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 9002893911361545863218) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 8560280160873489334360) (lf 4630814725)) (node (lf 1384489) (lf 756688307798474776) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339946054) (lf 1062954524816015372) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121147495) (lf 846751500763168776) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973575) (lf 107212584894488) (lf 1140973575) (lf 1140973575)) (node (lf 4362461201) (lf 1116978477548699676) (lf 4362461201) (lf 4362461201)) (node (lf 6510288921) (lf 122610311200804) (lf 6510288921) (lf 6510288921)) (node (lf 68727329235005) (lf 945837291111481364) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31338296188937) (lf 878307492667850806) (lf 31338296188937) (lf 31338296188937)) (node (lf 102816351084699) (lf 1116988373153480750) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 122608834625592) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 990895278289027108) (lf 3285391) (lf 3285391))) (node (node (lf 516111) (lf 83569326358544) (lf 516111) (lf 516111)) (node (lf 56630687948871) (lf 860285394489851912) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040960235) (lf 972888583004946506) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 972886377069330488) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 9297978751853001097240) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 1004410478975811604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393785) (lf 1044909887320424456) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570207763) (lf 878307490923020316) (lf 5570207763) (lf 5570207763)) (node (lf 16308986035) (lf 819747498674798632) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961242) (lf 891817740720455718) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872513900345131228) (lf 945837291111645204) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 972865490711117960) (lf 1116999922454822970) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 139101174472891) (lf 864793389479493690) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 972880879511134268) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 990910671452045348) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627507527822) (lf 92365419511824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638143175) (lf 972882532000006152) (lf 15638143175) (lf 15638143175)) (node (lf 1941739) (lf 990907373118521426) (lf 1941739) (lf 1941739)) (node (lf 3195211) (lf 8560199080687033729084) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548869) (lf 3490139) (lf 8117513256112264724548) (lf 548869)) (node (lf 1368227) (lf 105559559241744) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 747674510333100044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 1044956072647655516) (lf 7852679251) (lf 7852679251))) (node (node (lf 756688309476966532) (lf 107214061027344) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15771984011) (lf 6862945485923151052828) (lf 15771984011) (lf 15771984011)) (node (lf 7852302357) (lf 1062972117538930708) (lf 7852302357) (lf 7852302357)) (node (lf 1153058410315284696) (lf 8707836055084459556872) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86321931657349) (lf 92369916395560) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 981877085260431400) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353243) (lf 891817740988891178) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 8117513229723985657876) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 138551552344142) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 9298276011418640646208) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 990899676537126980) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 9002812842170206535722) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3228009) (lf 9003002008747719229510) (lf 1597587)) (node (lf 127005338443943) (lf 6420169582758764707864) (lf 127005338443943) (lf 127005338443943)) (node (lf 1810629) (lf 945860934504169484) (lf 1810629) (lf 1810629)) (node (lf 8389599349) (lf 6936606350433440595976) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206973497100812292) (lf 13087146000) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 91277957943849737030778894) (lf 7084387479601361141788) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191327264458147414166) (lf 108858027065380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 8117414146134136815628) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 95668451147822) (lf 14429642899) (lf 14429642899)) (node (lf 11511056563710617518104) (lf 9150422825756193669166) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 843877) (lf 990896933328093234) (lf 843877) (lf 843877)) (node (lf 8657969249) (lf 103358120001572) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117288054694580748428) (lf 136352529055856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 1135043453861691488) (lf 581699) (lf 581699)) (node (lf 136904835915945) (lf 972886377539240006) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522871) (lf 882808885621522488) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 9003056064037875679324) (lf 13221666949)) (node (lf 57727112241189) (lf 6862972505321892069400) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 105013292859412) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 1044909887320260616) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 107212585041944) (lf 5301985295) (lf 5301985295)) (node (lf 7583834153) (lf 6715398561528040243240) (lf 7583834153) (lf 7583834153)) (node (lf 16711885015) (lf 129749620613156) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 1062930883167944724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252200188107210760) (lf 107214598307894) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 9150422830154240180278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 118760074313784) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 972885277557686308) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 756690501989793808) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 846751503112175624) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 990902975072010314) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 1044953867785797688) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 13086515216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 864774697781821464) (lf 57728185999369) (lf 57728185999369)) (node (lf 5973368853) (lf 909832138022010900) (lf 5973368853) (lf 5973368853)) (node (lf 66528305946681) (lf 7969840191345168711688) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 107212853477404) (lf 10403094675) (lf 10403094675)) (node (lf 16443138197) (lf 837761896110571560) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029675210) (lf 945860936248999974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9335178535360133824700) (lf 1062930883168108564) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3959660571) (lf 981891934036115520) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 963872581281824826) (lf 12685107357) (lf 12685107357)) (node (lf 7852564517) (lf 1062952873400983612) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 1044956066809085988) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 819750793317302288) (lf 4362346525) (lf 4362346525)) (node (lf 1908933) (lf 1004423672310235144) (lf 1908933) (lf 1908933)) (node (lf 2072813) (lf 1044957723190165586) (lf 2072813) (lf 2072813)) (node (lf 3359055) (lf 8117540273311982485564) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 8117540277710028996676) (lf 77978150488493595035746308)) (node (lf 1315106069458231330) (lf 6443089936) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14698504331) (lf 105012756152332) (lf 14698504331) (lf 14698504331)) (node (lf 16846332147) (lf 1062970465587028060) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033517067) (lf 107214866432016) (lf 5033517067) (lf 5033517067)) (node (lf 15906349227) (lf 756690506821730332) (lf 15906349227) (lf 15906349227)) (node (lf 1761367) (lf 122606686879780) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 666609714423037964) (lf 2056315) (lf 2056315))) (node (node (lf 702645114753925252) (lf 1134999473395925027) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1107989974220062870) (lf 1116985074618597416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138553297944732) (lf 990896932791222314) (lf 138553297944732) (lf 138553297944732)) (node (lf 2023615) (lf 8707836061681529323540) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 117658683834454) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 7516979278) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 1044957722250641476) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 9002893906963499352106) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3195245) (lf 9003074068540780544074) (lf 1409359877)) (node (lf 100617059360903) (lf 702645112269930520) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810573) (lf 972854491702034444) (lf 1810573) (lf 1810573)) (node (lf 16980549875) (lf 666607515399782408) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537246859) (lf 878287699444989976) (lf 10537246859) (lf 10537246859)) (node (lf 855780147877691534) (lf 864776896805077020) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1777753) (lf 122609103093796) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 7969876222341210996748) (lf 16846250171) (lf 16846250171))) (node (node (lf 7896026202252887867526) (lf 95665028358190) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487979) (lf 9150449847353957941294) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 1062954527366152242) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 115454224302116) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615890572) (lf 702645106632753168) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 630578720997998600) (lf 1630403) (lf 1630403)) (node (lf 15638241449) (lf 1004423676470984774) (lf 15638241449) (lf 15638241449)) (node (lf 3359035) (lf 1098981670956531768) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 783709905562746904) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222074355730) (lf 1004393986301149204) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 9002758780282980319240) (lf 16712130775) (lf 16712130775))) (node (node (lf 9346855575561) (lf 1135014318682636312) (lf 9346855575561) (lf 9346855575561)) (node (lf 11289668611578869858322) (lf 783718701655769128) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136354006220952) (lf 134155384815652) (lf 136354006220952) (lf 136354006220952)) (node (lf 139105067245789) (lf 9002758786880050085908) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 88520954912905) (lf 1135014320695902262) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311931) (lf 9150449851752004452406) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 129755190755384) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 1098986069003108388) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 85768349646864) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 891817738707189768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 1062960575552520266) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 1098999263142838328) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9739988966106397196292) (lf 107214866432035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127554691580040) (lf 83569326800920) (lf 127554691580040) (lf 127554691580040)) (node (lf 7852417093) (lf 945837291984273428) (lf 7852417093) (lf 7852417093)) (node (lf 113643491687329514818043960) (lf 7305793433487435923464) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 14161207443) (lf 14161207443)) (node (lf 134153036513428) (lf 864783492666884136) (lf 134153036513428) (lf 134153036513428)) (node (lf 9224371956382669815962) (lf 990896932522786854) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 7748479269057321205780) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 105564055928896) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 9298276008120105762874) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 1004411581708681284) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 1099005860212703268) (lf 3408159) (lf 3408159))) (node (node (lf 6509830169) (lf 95663954444304) (lf 6509830169) (lf 6509830169)) (node (lf 15637979273) (lf 1062924286098661384) (lf 15637979273) (lf 15637979273)) (node (lf 7584210991) (lf 1098993770618060882) (lf 7584210991) (lf 7584210991)) (node (lf 3227987) (lf 8560280145480326545468) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 8560280149878373056580) (lf 1335429)) (node (lf 1368103) (lf 119853210615824) (lf 1368103) (lf 1368103)) (node (lf 1941707) (lf 882810539720867852) (lf 1941707) (lf 1941707)) (node (lf 16577880243) (lf 1062977068226936936) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 107215269134352) (lf 13624254603) (lf 13624254603)) (node (lf 15839232170) (lf 7084333436405832597532) (lf 15839232170) (lf 15839232170)) (node (lf 47834326425623) (lf 12818251812) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 9002677717688710758412) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838659603) (lf 878301994572759086) (lf 5838659603) (lf 5838659603)) (node (lf 66524816023607) (lf 7084369475098456277038) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 105015306289202) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 91263223513124) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 119859854442586) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 117655261151318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642341) (lf 1098986074036666436) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195187) (lf 945853783786061874) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 8560280157574954451026) (lf 2483134469)) (node (lf 8486322024707362447522) (lf 6862945483724127797272) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906414733) (lf 1004423672578670604) (lf 15906414733) (lf 15906414733)) (node (lf 16980549861) (lf 7969660047360073564168) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155205) (lf 878301993096364056) (lf 1155205) (lf 1155205)) (node (lf 8781505959233624260750) (lf 85768350056476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769431) (lf 118753631862820) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727732084845) (lf 765693303332306964) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31337759301641) (lf 1135002774548742190) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558541550665770) (lf 9150548926545760272430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892581) (lf 107764957872184) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 129749620293668) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 837753097467133968) (lf 221207) (lf 221207)) (node (lf 1459221259480481796) (lf 105012487553032) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 1062972120894373958) (lf 7315742795) (lf 7315742795)) (node (lf 3326269) (lf 990899676335603768) (lf 3326269) (lf 3326269)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 2751766537) (lf 7084369463003828371480) (lf 2751766537) (lf 2751766537)) (node (lf 1089990970954113218) (lf 122605479067668) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 909801896486043656) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035172900632860393480) (lf 783712101566103580) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12550856883) (lf 7084369471799921393704) (lf 12550856883) (lf 12550856883)) (node (lf 51133398212635) (lf 122606687027238) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224719037) (lf 9002812830075578630164) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7969714099905612644488) (lf 981891933633462330) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1423205656265465914) (lf 1116992771199860790) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315726437) (lf 882810542942093372) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 972892974139195428) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 837761893560287248) (lf 1564823) (lf 1564823)) (node (lf 13356277897) (lf 909801897895477256) (lf 13356277897) (lf 13356277897)) (node (lf 1639371844329750628) (lf 1099000918181838922) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260743) (lf 8117450201319434911804) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740061028098951421956) (lf 13087146019) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1400875) (lf 981868288093667352) (lf 1400875) (lf 1400875)) (node (lf 7852499033) (lf 1004421474092253204) (lf 7852499033) (lf 7852499033)) (node (lf 136905775554777) (lf 8117450172732132589576) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1220629) (lf 864783498371137576) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 864783494948585512) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1062954526560845862) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 7748515297854340235284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 1116999922857476160) (lf 12550627475) (lf 12550627475)) (node (lf 2072765) (lf 963875880890449984) (lf 2072765) (lf 2072765)) (node (lf 1892455) (lf 945863686705791044) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 7969876236634862157862) (lf 3178789) (lf 3178789))) (node (node (lf 10805813401) (lf 864791188308672528) (lf 10805813401) (lf 10805813401)) (node (lf 15638143113) (lf 1099000913752653832) (lf 15638143113) (lf 15638143113)) (node (lf 7449731119) (lf 1004423677678944344) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 7453376426261984362564) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 7969903274725300846660) (lf 90117)) (node (lf 319523) (lf 105558351282192) (lf 319523) (lf 319523)) (node (lf 58829174300683) (lf 76972189581324) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584194665) (lf 1062972122102333528) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268778629) (lf 92363473354768) (lf 10268778629) (lf 10268778629)) (node (lf 15772016811) (lf 9298275989428408090648) (lf 15772016811) (lf 15772016811)) (node (lf 7852499013) (lf 1044957719029415956) (lf 7852499013) (lf 7852499013)) (node (lf 141303956185305) (lf 8560235080896750436360) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86321931657363) (lf 981891932425502760) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 963862686750916648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321693) (lf 882810541734133802) (lf 6510321693) (lf 6510321693)) (node (lf 2105535) (lf 9002893894868871446548) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 13087014990) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 1135012667535917120) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 972885278027612228) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 9002983976757023670310) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3342691) (lf 9003074065242245660740) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 136347495825424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611403) (lf 1004411577950584844) (lf 15906611403) (lf 15906611403)) (node (lf 2007157) (lf 1099008059235991647) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 10939531280) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 6863008536317934354460) (lf 1433647) (lf 1433647)) (node (lf 135804250415315) (lf 107758515421220) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599027) (lf 972854491232010252) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282175639) (lf 107214061289518) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023593) (lf 7084387489496965791790) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095537184) (lf 945860937054306354) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034801) (lf 990885382684229668) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572181645) (lf 13087146080) (lf 121506572181645) (lf 121506572181645)) (node (lf 140750441922720) (lf 1135026961187078234) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196226605860044840) (lf 1004413780866187334) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359031) (lf 8117513246216660074546) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9003002018643323879512) (lf 9463472261)) (node (lf 2751782949) (lf 9150341748868272947224) (lf 2751782949) (lf 2751782949)) (node (lf 12322848423038629232654) (lf 1062926485121916940) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8121147479) (lf 882780298319003656) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 963859940656201752) (lf 3154255887) (lf 3154255887)) (node (lf 7583834159) (lf 1134992876326617116) (lf 7583834159) (lf 7583834159)) (node (lf 8120901657) (lf 127556167467044) (lf 8120901657) (lf 8120901657)) (node (lf 68726792364093) (lf 972858889278357524) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48932092846089) (lf 107214598160438) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010609527555859234970) (lf 1135002771931398190) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 122609103093816) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1044938474622779428) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 83570400100368) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 1004400582565707784) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 972888576562495562) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 972892974139195448) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 3825541129) (lf 7084387477402337886232) (lf 3825541129) (lf 3825541129)) (node (lf 6241853523) (lf 891817739512496148) (lf 6241853523) (lf 6241853523)) (node (lf 66528440295481) (lf 1062924286098341896) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3422773267) (lf 107212853329948) (lf 3422773267) (lf 3422773267)) (node (lf 8929061901273685835922) (lf 9150404808059149271080) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439179) (lf 1004411579695415334) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 972858889278521364) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1269787) (lf 1269787)) (node (lf 1548475) (lf 864793390553235514) (lf 1548475) (lf 1548475)) (node (lf 7315693637) (lf 972882535489667132) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 1044953867785797668) (lf 3424537) (lf 3424537))) (node (node (lf 1318945) (lf 92366493253648) (lf 1318945) (lf 1318945)) (node (lf 14564253833) (lf 972852292678778888) (lf 14564253833) (lf 14564253833)) (node (lf 16980484325) (lf 1004423677276291154) (lf 16980484325) (lf 16980484325)) (node (lf 3244363) (lf 7969939299124273365052) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 90119) (lf 3318163) (lf 8560235113882099269700) (lf 90119)) (node (lf 1400995) (lf 105560632983568) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 1004393985764278284) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 1044956066809110620) (lf 7852679219) (lf 7852679219))) (node (node (lf 1138699) (lf 100066497314832) (lf 1138699) (lf 1138699)) (node (lf 102816082649227) (lf 7084306414808068325404) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262711205956) (lf 1098983322371915796) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1121531563521933528) (lf 9002983960264349253640) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10537345173) (lf 92366493474856) (lf 10537345173) (lf 10537345173)) (node (lf 855784546461073558) (lf 92366493712424) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853149) (lf 909832139498405930) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 9002956945263654748180) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 981902379597906006) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 981902372551442510) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1004423676336767044) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 990885382684344362) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 9003074066341757288518) (lf 7158066364012550996100)) (node (lf 100616656707719) (lf 6715317487938654404632) (lf 100616656707719) (lf 100616656707719)) (node (lf 1941701) (lf 945832893937762316) (lf 1941701) (lf 1941701)) (node (lf 8121131109) (lf 7231754255613330292744) (lf 8121131109) (lf 8121131109))) (node (node (lf 1206980094371930122) (lf 136352529055760) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 96218744414351) (lf 837755299040804892) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571222) (lf 122608834625572) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 8560136003903971360780) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 107214061436974) (lf 12282159239) (lf 12282159239)) (node (lf 11511308769138242404392) (lf 7896071250339426730030) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 876645) (lf 990889780932476978) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 107756703383588) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939732) (lf 138549404860528) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 1135043453861691504) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 1004421477447696454) (lf 15638257833) (lf 15638257833)) (node (lf 3178809) (lf 972880879511109688) (lf 3178809) (lf 3178809)))) (node (node (node (lf 882786900221427845) (lf 3187075) (lf 9003074085033454960744) (lf 882786900221427845)) (node (lf 3825541159) (lf 7084333434206809341976) (lf 3825541159) (lf 3825541159)) (node (lf 6107619411) (lf 81370236092436) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 1098953083654012936) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222795) (lf 89620399128600) (lf 11745222795) (lf 11745222795)) (node (lf 7583637521) (lf 6862972514117985091624) (lf 7583637521) (lf 7583637521)) (node (lf 14564384921) (lf 129757338239012) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672121417788) (lf 1098959680723779604) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107194376) (lf 100066497790006) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 9297996782744185028662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 122610042732600) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 990899676335603748) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 783712100156669968) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 882810539452432392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 1004423676739420234) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 1062968266563715128) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 107213658325027) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 864774698855563288) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241804357) (lf 909808494965243924) (lf 6241804357) (lf 6241804357)) (node (lf 66527500640313) (lf 8117414143935113560072) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 89620667564060) (lf 12013707411) (lf 12013707411)) (node (lf 16443220117) (lf 837761897184313384) (lf 16443220117) (lf 16443220117)) (node (lf 8191345281055680184474) (lf 1004418176765280294) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872510601273245884) (lf 1098959680723943444) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107144219) (lf 105564055797824) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 981886980865081402) (lf 16980091067) (lf 16980091067)) (node (lf 6778560549) (lf 1098983325056270396) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 1062970465587003428) (lf 3490077) (lf 3490077))) (node (node (lf 6509830173) (lf 837765192095219728) (lf 6509830173) (lf 6509830173)) (node (lf 1613961) (lf 1044940126038065160) (lf 1613961) (lf 1613961)) (node (lf 1957999) (lf 1062964973599031378) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 8560262131081817030716) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 8560262135479863541828) (lf 1106053)) (node (lf 10773348921001831055364) (lf 117654187327504) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053962173196812426) (lf 76972189745164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 1062972122370768988) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 105557411520528) (lf 9597722763) (lf 9597722763)) (node (lf 15906201741) (lf 9150341751067296202780) (lf 15906201741) (lf 15906201741)) (node (lf 48934106587207) (lf 105014769303588) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615731) (lf 6936642381429482881036) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 1134999473396146216) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1134999473396514856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1004423674591936554) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 9002983966861419020308) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 117660831318102) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575929) (lf 136347495694414) (lf 4362575929) (lf 4362575929)) (node (lf 9076870068535266164902) (lf 1062957277017636932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 9002956957358282653738) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 8117540285406610391122) (lf 2483101701)) (node (lf 127005875364007) (lf 9150287705672744402968) (lf 127005875364007) (lf 127005875364007)) (node (lf 1941645) (lf 1004421473555382284) (lf 1941645) (lf 1941645)) (node (lf 139104933028069) (lf 6936642379230459625480) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155211) (lf 878294296514854936) (lf 1155211) (lf 1155211)) (node (lf 1071961176664260774) (lf 864776897878818844) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510288983) (lf 115461539381284) (lf 6510288983) (lf 6510288983)) (node (lf 16846119099) (lf 8560172032700990390284) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253401) (lf 107214061568046) (lf 1253401) (lf 1253401)) (node (lf 67624059232307) (lf 9298023799943902789678) (lf 67624059232307) (lf 67624059232307)) (node (lf 942183) (lf 1062972119552196658) (lf 942183) (lf 942183)) (node (lf 17249018049) (lf 118753161838628) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 756688302966505488) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1004379691844468744) (lf 1663171) (lf 1663171)) (node (lf 16712016041) (lf 1044943978019749958) (lf 16712016041) (lf 16712016041)) (node (lf 3391803) (lf 891820483057057848) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 9150368770466037219352) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361377491) (lf 860280997248581652) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 7231889363602151653384) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973581) (lf 878294296783290396) (lf 1140973581) (lf 1140973581)) (node (lf 11289920815357227327522) (lf 9150368779262130241576) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1794139) (lf 860280998456541222) (lf 1794139) (lf 1794139)) (node (lf 139105067245757) (lf 9002776801278559600660) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 119307817394325) (lf 878307492936286266) (lf 119307817394325) (lf 119307817394325)) (node (lf 68723570860061) (lf 9298023804341949300790) (lf 68723570860061) (lf 68723570860061)) (node (lf 1597603) (lf 129757338239032) (lf 1597603) (lf 1597603)) (node (lf 3178765) (lf 972886377069330468) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 85769423388688) (lf 1564827) (lf 1564827)) (node (lf 1630405) (lf 891787499385962504) (lf 1630405) (lf 1630405)) (node (lf 1941613) (lf 1062960569982378058) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 7305793462074738245692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740061023700435124228) (lf 107215269134371) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127554691580040) (lf 963853889584152600) (lf 127554691580040) (lf 127554691580040)) (node (lf 5570600981) (lf 1004418175557320724) (lf 5570600981) (lf 5570600981)) (node (lf 113643749955258445145505848) (lf 7453367386077380771848) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 878297596123529256) (lf 12013756563) (lf 12013756563)) (node (lf 16376021140) (lf 7896071247040891846696) (lf 16376021140) (lf 16376021140)) (node (lf 1810525) (lf 1004423674323501094) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 7969840197942238478356) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 105560633008192) (lf 10537361547) (lf 10537361547)) (node (lf 16980123837) (lf 105559559356480) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 909834889686761540) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 1099008059235991588) (lf 3440927) (lf 3440927))) (node (node (lf 4362346513) (lf 95665028186128) (lf 4362346513) (lf 4362346513)) (node (lf 1908953) (lf 1062972116733624328) (lf 1908953) (lf 1908953)) (node (lf 7449960527) (lf 1099000918718709842) (lf 7449960527) (lf 7449960527)) (node (lf 3391829) (lf 8707854098070271393852) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 8707854102468317904964) (lf 1597573)) (node (lf 30239724216359) (lf 1135026961187029008) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663117) (lf 882782499154460684) (lf 1663117) (lf 1663117)) (node (lf 16846315731) (lf 1062977062656868447) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476787339) (lf 13086867472) (lf 11476787339) (lf 11476787339)) (node (lf 15839084684) (lf 7895990175650529263644) (lf 15839084684) (lf 15839084684)) (node (lf 103367511432038939215151174) (lf 14965735460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8255332443) (lf 76969572335628) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838659591) (lf 837765199141748782) (lf 5838659591) (lf 5838659591)) (node (lf 31339772715033) (lf 819750796135940142) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827035) (lf 122607492333618) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 972868784883023908) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 119857707090010) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624304800) (lf 1117010363385905238) (lf 106115624304800) (lf 106115624304800)) (node (lf 66528037642281) (lf 1098986069003329604) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 7231970451485188653106) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 9003002015344788996178) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 7084306412609045069848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062970471896088716) (lf 1044940126306500620) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135043461982863588) (lf 9002677715489687502856) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1286285) (lf 878304192119652376) (lf 1286285) (lf 1286285)) (node (lf 4362461225) (lf 963856088607408156) (lf 4362461225) (lf 4362461225)) (node (lf 53332287348761) (lf 122610042732580) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727732019261) (lf 81367618846740) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31337759285257) (lf 1135014320159031342) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 95665028595758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 107758515421240) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 134148203675684) (lf 3195139) (lf 3195139))) (node (node (lf 778267) (lf 864774695634010128) (lf 778267) (lf 778267)) (node (lf 1613957) (lf 122604673597448) (lf 1613957) (lf 1613957)) (node (lf 7315742763) (lf 1098987168514957382) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 1044942872669356088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 7046766629) (lf 819738701508034584) (lf 7046766629) (lf 7046766629)) (node (lf 981902380672499858) (lf 846758100181942292) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 945830694041878536) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 878297595318222876) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 819747496393097256) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 860290894061338662) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664527069) (lf 846758097833099284) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 972865490711134356) (lf 107214866743354) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1423205656265465884) (lf 1116992771199991862) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7852597349) (lf 882808887433527356) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 990907372917112868) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 864783491727163408) (lf 1826967) (lf 1826967)) (node (lf 1777863) (lf 1004413776705437704) (lf 1777863) (lf 1777863)) (node (lf 1639378441399517284) (lf 972892981051457618) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293511) (lf 8560172059089269456956) (lf 3293511) (lf 3293511)))) (node (node (node (lf 92919001325703) (lf 107212584452112) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736874783047434250) (lf 83570400690200) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241853461) (lf 990873288258060308) (lf 6241853461) (lf 6241853461)) (node (lf 136905775456473) (lf 8560172030501967134728) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944596496403) (lf 864783491928686632) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796967) (lf 9150449844055423057960) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369947) (lf 1098983323579875366) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 7969876226739257507860) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 1135014321366990912) (lf 14698111123) (lf 14698111123)) (node (lf 16980091037) (lf 9150548936441364922432) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 945863680263340100) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 9002893904764476096550) (lf 3195173) (lf 3195173))) (node (node (lf 12953329821) (lf 100063074762768) (lf 12953329821) (lf 12953329821)) (node (lf 1044953874094915720) (lf 860268902083624972) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040943791) (lf 1044953873624399960) (lf 16040943791) (lf 16040943791)) (node (lf 3490135) (lf 7748524331441874059332) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 8117477227315245695044) (lf 155653)) (node (lf 352291) (lf 963875879145439248) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 122604942032908) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 1098997069152944216) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11342520453) (lf 107213658325008) (lf 11342520453) (lf 11342520453)) (node (lf 12550758539) (lf 6420223628153316507676) (lf 12550758539) (lf 12550758539)) (node (lf 6241689621) (lf 1062954525352886292) (lf 6241689621) (lf 6241689621)) (node (lf 9445854497302812360920) (lf 9002956938666584981512) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10268876947) (lf 107213658783784) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 9150548923247225389096) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 882798991828877354) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056439) (lf 9002920916466635718676) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 10939662414) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 1116998268758130752) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 1004421477313478724) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 7231925411090868355114) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3178857) (lf 8117513257211776352326) (lf 1597579)) (node (lf 100617059377319) (lf 138546787516432) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832722061) (lf 909832137485139980) (lf 14832722061) (lf 14832722061)) (node (lf 8121131123) (lf 5460866824533992112136) (lf 8121131123) (lf 8121131123))) (node (node (lf 15944059559947) (lf 13087014928) (lf 15944059559947) (lf 15944059559947)) (node (lf 3154468903) (lf 7084369465202851627036) (lf 3154468903) (lf 3154468903)) (node (lf 118211661586583) (lf 122608700391460) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 990868890009927692) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429659287) (lf 963877534318641198) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023577) (lf 837765194645454894) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 972882534818578482) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 97860293378084) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730837) (lf 136352529055840) (lf 121508719730837) (lf 121508719730837)) (node (lf 1597507) (lf 136347495825504) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028456) (lf 945864779774967878) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424567) (lf 9002956961756329164850) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 9003056061838852423768) (lf 10000343173)) (node (lf 31338833174565) (lf 9297915701458217795608) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920488879339945998) (lf 1098983321835044876) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147447) (lf 972852292208590856) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 963877532842246168) (lf 5301739535) (lf 5301739535)) (node (lf 7583686673) (lf 1134992876326748188) (lf 7583686673) (lf 7583686673)) (node (lf 66526963769369) (lf 127558314950692) (lf 66526963769369) (lf 66526963769369)) (node (lf 114852675792889672658419804) (lf 990873288056274964) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054144109948558278664) (lf 963877534855512118) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 9224227824150620029098) (lf 9298276001523035996206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 115461539381304) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1098981670956531748) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 1116976278524854288) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 105012487716872) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726059) (lf 1004421477716131914) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 990907372917112888) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 7046897705) (lf 9150422813661565763608) (lf 7046897705) (lf 7046897705)) (node (lf 5973368901) (lf 891794096455729172) (lf 5973368901) (lf 5973368901)) (node (lf 66528306077785) (lf 7231970428395444469768) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 963877533110681628) (lf 5570453523) (lf 5570453523)) (node (lf 12685041813) (lf 9297978760649094119464) (lf 12685041813) (lf 12685041813)) (node (lf 121510733439131) (lf 909832139229970470) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 990873288056438804) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1946378259) (lf 107215269249088) (lf 1946378259) (lf 1946378259)) (node (lf 12685107357) (lf 9150449853951027707962) (lf 12685107357) (lf 12685107357)) (node (lf 7315693605) (lf 990895278490615868) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 1062968266563715108) (lf 3490073) (lf 3490073))) (node (node (lf 2214830105) (lf 1116985074618007568) (lf 2214830105) (lf 2214830105)) (node (lf 15637995657) (lf 1004421473286946824) (lf 15637995657) (lf 15637995657)) (node (lf 16980484325) (lf 1044950575089516626) (lf 16980484325) (lf 16980484325)) (node (lf 3293515) (lf 8117513251714218213436) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155655) (lf 3375457) (lf 8707809066472044118084) (lf 155655)) (node (lf 1466531) (lf 1116998268757737488) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 860280996711710732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 1044957723861254236) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885787659) (lf 107214597963792) (lf 2885787659) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 8043537106642709839900) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262711205908) (lf 1099000914557960212) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1153058410315186392) (lf 8560280116893024223240) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10268876933) (lf 107213658914856) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220161190) (lf 1116985074618466344) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103053766813) (lf 945860936517435434) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 8117540251321749930004) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 117660831187030) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 117654187327566) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1044942878508122180) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 7453367404769078444074) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3342697) (lf 8117513259410799607882) (lf 1089541)) (node (lf 127005875314855) (lf 7084252369413516525592) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613965) (lf 1004418175020449804) (lf 1613965) (lf 1613965)) (node (lf 139104933028083) (lf 7969624018563054534664) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1206980094170578948) (lf 138549404860432) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384971431) (lf 837755300114546716) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061472918) (lf 111063492804644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 7305793435686459179020) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 95665028186147) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242289688) (lf 864786792409727022) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 942181) (lf 1004423675128807474) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 108856349229092) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117414157133615939724) (lf 138551552344176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 107764958093380) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 990900782491205702) (lf 16712016101) (lf 16712016101)) (node (lf 3211577) (lf 990895278289027128) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 7895990173451506008088) (lf 2751782921) (lf 2751782921)) (node (lf 7718232147) (lf 122605478903828) (lf 7718232147) (lf 7718232147)) (node (lf 16712130803) (lf 747672308692598792) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 107212585173016) (lf 11745222791) (lf 11745222791)) (node (lf 7583834129) (lf 7084333443002902364200) (lf 7583834129) (lf 7583834129)) (node (lf 136903762043033) (lf 134153237332004) (lf 136903762043033) (lf 136903762043033)) (node (lf 114852675792886373586534460) (lf 7231871355800711905300) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84122774184073) (lf 107214598438966) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 864791190456238134) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 120952655151160) (lf 1925315) (lf 1925315)) (node (lf 3227913) (lf 1044942872669356068) (lf 3227913) (lf 3227913))) (node (node (lf 1826977) (lf 837755296490422288) (lf 1826977) (lf 1826977)) (node (lf 15503909063) (lf 882780300131205128) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 1044946177043005514) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 1098997064119550008) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13745036271623) (lf 107214061027363) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342758024) (lf 9150449835259330035736) (lf 11342758024) (lf 11342758024)) (node (lf 7852499027) (lf 1004413777510744084) (lf 7852499027) (lf 7852499027)) (node (lf 113643749955258445950943320) (lf 8560136001704948105224) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 107212853608476) (lf 14161191059) (lf 14161191059)) (node (lf 12617924756) (lf 9150422822457658785832) (lf 12617924756) (lf 12617924756)) (node (lf 9224371956933029675162) (lf 972882534013272102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 7231970434992514236436) (lf 1056891) (lf 1056891))) (node (node (lf 6107127827) (lf 107215269396544) (lf 6107127827) (lf 6107127827)) (node (lf 1581245) (lf 1135009369001033786) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 891820491177246788) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 1098999263142838308) (lf 3522845) (lf 3522845))) (node (node (lf 2214797329) (lf 864786790262095888) (lf 2214797329) (lf 2214797329)) (node (lf 15638143173) (lf 1044909887320743944) (lf 15638143173) (lf 15638143173)) (node (lf 7584211047) (lf 1062972121699680338) (lf 7584211047) (lf 7584211047)) (node (lf 3490127) (lf 8707836083671761879100) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 8707836088069808390212) (lf 1138821)) (node (lf 10773348921001831055364) (lf 117655261069328) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663173) (lf 122604942196748) (lf 1663173) (lf 1663173)) (node (lf 16443662515) (lf 1098999268176199772) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403029131) (lf 105564055535632) (lf 10403029131) (lf 10403029131)) (node (lf 15906349197) (lf 9297915703657241051164) (lf 15906349197) (lf 15906349197)) (node (lf 65426915254343) (lf 105015306240036) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615723) (lf 7231790286609372577804) (lf 8389615723) (lf 8389615723))) (node (node (lf 3691192343) (lf 1135014319756378152) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 9298275998224501112872) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 1044940128319766570) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 9003056024455457079316) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663780156267462668) (lf 1117010368419266646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362543137) (lf 138546787385422) (lf 4362543137) (lf 4362543137)) (node (lf 1908841) (lf 1062957271447494724) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 9003001993354556440618) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3342701) (lf 8560262143176444936274) (lf 4630585349)) (node (lf 127005338427527) (lf 6420223625954293252120) (lf 127005338427527) (lf 127005338427527)) (node (lf 15906611397) (lf 990896930777956364) (lf 15906611397) (lf 15906611397)) (node (lf 16980582645) (lf 7231790284410349322248) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537246853) (lf 783715955561054232) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260750) (lf 9150449837458353291292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120901719) (lf 122609640030244) (lf 8120901719) (lf 8120901719)) (node (lf 9298289549712696230074) (lf 8707745985290935238668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13745439023113) (lf 1116988376039227438) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232299) (lf 963865984212058158) (lf 67624059232299) (lf 67624059232299)) (node (lf 942187) (lf 1099000916571226162) (lf 942187) (lf 942187)) (node (lf 141304157634752) (lf 120952453529636) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 270359) (lf 783709901133381648) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 860268901815189512) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425576) (lf 1044943972181205062) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506491) (lf 945863679390810168) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 9297942723055982067736) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953375891) (lf 860285395295158292) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 846751500763332616) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973577) (lf 783712100156727324) (lf 1140973577) (lf 1140973577)) (node (lf 11289920813158002606098) (lf 9297942731852075089960) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 860285396503117862) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719085) (lf 7231925398996240449556) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 119307280490633) (lf 107214866595898) (lf 119307280490633) (lf 119307280490633)) (node (lf 68723839311901) (lf 100062001217590) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 134153237332024) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195149) (lf 1098987168514752548) (lf 3195149) (lf 3195149))) (node (node (lf 1826971) (lf 783718697226534928) (lf 1826971) (lf 1826971)) (node (lf 14564253893) (lf 1004411577682149384) (lf 14564253893) (lf 14564253893)) (node (lf 68727060930661) (lf 1098989372571549770) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211591) (lf 7748515319844572790844) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098481635332) (lf 119859854393379) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127554691580040) (lf 963853890657894424) (lf 127554691580040) (lf 127554691580040)) (node (lf 7852417045) (lf 972882532805312532) (lf 7852417045) (lf 7852417045)) (node (lf 113643749955257345633878072) (lf 7748515291257270468616) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161240211) (lf 878304193193394216) (lf 14161240211) (lf 14161240211)) (node (lf 134153036513428) (lf 8043645199630836695080) (lf 134153036513428) (lf 134153036513428)) (node (lf 6510321755) (lf 1044940128051331110) (lf 6510321755) (lf 6510321755)) (node (lf 1007727) (lf 8560136008302017871892) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 107215269527616) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472861) (lf 105560633098304) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547845) (lf 909834883244310596) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 1044926379994841126) (lf 3490079) (lf 3490079))) (node (node (lf 6509830161) (lf 1116988373152940048) (lf 6509830161) (lf 6509830161)) (node (lf 1777801) (lf 1098983321566609416) (lf 1777801) (lf 1777801)) (node (lf 7449927759) (lf 990910678095855704) (lf 7449927759) (lf 7449927759)) (node (lf 3424597) (lf 9003002003250161090620) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 9003002007648207601732) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 7516979216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832722117) (lf 1004410478438940684) (lf 14832722117) (lf 14832722117)) (node (lf 16846315699) (lf 1099005865245966440) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 117660831105040) (lf 11476885643) (lf 11476885643)) (node (lf 129754989936780) (lf 783712103512260636) (lf 129754989936780) (lf 129754989936780)) (node (lf 103367511432038939215151126) (lf 105015977410596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255266907) (lf 846753699786424332) (lf 8255266907) (lf 8255266907))) (node (node (lf 5838921751) (lf 878304193596047406) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 819750797209681966) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 882810542271004722) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 1044926379994693668) (lf 8658067569) (lf 8658067569))) (node (node (lf 88521223348365) (lf 119859854573658) (lf 88521223348365) (lf 88521223348365)) (node (lf 140750441922748) (lf 1135024762163822678) (lf 140750441922748) (lf 140750441922748)) (node (lf 108807751488355205487820840) (lf 1099000917779185732) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277107) (lf 7748479285549995622450) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 8707908153360427843666) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 7895963151853741735960) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028197556295) (lf 1044912086343999500) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023543) (lf 747672307484622856) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 864780748853870616) (lf 1171471) (lf 1171471)) (node (lf 3154452497) (lf 981870487116922908) (lf 3154452497) (lf 3154452497)) (node (lf 66526426882073) (lf 120959097602084) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329366109) (lf 846758097832935444) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945329673) (lf 878304194132918326) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550600218) (lf 1116988373153349678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 122608700391480) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 882808885621522468) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 963853888912556048) (lf 188431) (lf 188431)) (node (lf 15369543813) (lf 860278797419986952) (lf 15369543813) (lf 15369543813)) (node (lf 8255266891) (lf 1099000917913403462) (lf 8255266891) (lf 8255266891)) (node (lf 3375425) (lf 1062957271447273528) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 819738702581776408) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089988771729391762) (lf 882810540257738772) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 972852292208754696) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 878301993364799516) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 7896026211044618059816) (lf 16308953267) (lf 16308953267)) (node (lf 67626072629275) (lf 882810541465698342) (lf 67626072629275) (lf 67626072629275)) (node (lf 139104664527037) (lf 882786895388934164) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 972861642219094152) (lf 102265521045562) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559227) (lf 9298276005921082507318) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 909830485197799484) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 1062964968028782628) (lf 3457297) (lf 3457297))) (node (node (lf 1564815) (lf 963862685005709328) (lf 1564815) (lf 1564815)) (node (lf 1908935) (lf 945860934235734024) (lf 1908935) (lf 1908935)) (node (lf 16980484331) (lf 1004421478253002834) (lf 16980484331) (lf 16980484331)) (node (lf 3342663) (lf 9002893916859104002108) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10268778631) (lf 89620666875920) (lf 10268778631) (lf 10268778631)) (node (lf 10994736881380117200906) (lf 1116976278525444120) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852466245) (lf 1004423673115541524) (lf 7852466245) (lf 7852466245)) (node (lf 141303956283625) (lf 8707745983091911983112) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946329107) (lf 878307491728326696) (lf 1946329107) (lf 1946329107)) (node (lf 31339772796951) (lf 9298023796645367906344) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241869853) (lf 1099000915765919782) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 8117450179329202356244) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 117660831105102) (lf 12550627467) (lf 12550627467)) (node (lf 16980091037) (lf 981890279399964736) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 1004418178778546244) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 9002902911963730853926) (lf 3227941) (lf 3227941))) (node (node (lf 12953329817) (lf 1116992771199516688) (lf 12953329817) (lf 12953329817)) (node (lf 1663051) (lf 666609717040283660) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1044957723592818776) (lf 16040911023) (lf 16040911023)) (node (lf 3539287) (lf 7969885260326791331908) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 7969939303522319876164) (lf 286725)) (node (lf 417827) (lf 981890277923356688) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 860278797688422412) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1990771) (lf 1099000919121363032) (lf 1990771) (lf 1990771))) (node (node (lf 11342651529) (lf 95668450738192) (lf 11342651529) (lf 11342651529)) (node (lf 15772115115) (lf 6715371533333206204444) (lf 15772115115) (lf 15772115115)) (node (lf 7852498965) (lf 1062930883168428052) (lf 7852498965) (lf 7852498965)) (node (lf 1153058410315284712) (lf 8560262102494514708488) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312403) (lf 92366493253667) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 981877084186689576) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 1004410480452206634) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 7969939277134040809492) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 13087146062) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 1135012667536048192) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 990899682979577924) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 7748434245155675324458) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3211625) (lf 9002983994349209714758) (lf 1335443)) (node (lf 96218610196615) (lf 6198808653873847435288) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906463885) (lf 909804096918732812) (lf 15906463885) (lf 15906463885)) (node (lf 68727597867109) (lf 630578718380752904) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15944059559941) (lf 10939662352) (lf 15944059559941) (lf 15944059559941)) (node (lf 3154468879) (lf 9150404801462079504412) (lf 3154468879) (lf 3154468879)) (node (lf 9076798002144061571270) (lf 108864469516324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 7231970430594467725324) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 981891932828155950) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 837765195719196718) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450662432) (lf 1004421476105519154) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034753) (lf 972875381952888868) (lf 8658034753) (lf 8658034753))) (node (node (lf 6936696433977169445004) (lf 138551552344160) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 138546787516512) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 1004418178912763974) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 9003001997752602951730) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 9003074076237361938520) (lf 10000375941)) (node (lf 22542605918217) (lf 6715398552731947221016) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920488879339913230) (lf 1098955282677751820) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896951) (lf 990866690986508296) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301723147) (lf 981891931351760920) (lf 5301723147) (lf 5301723147)) (node (lf 4362412049) (lf 9298275991627431346204) (lf 4362412049) (lf 4362412049)) (node (lf 12691900407449987498008) (lf 129755190755364) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 114852675792889672658419772) (lf 1044916484390027284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210772) (lf 981891933365026870) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029082) (lf 7084387493895012302902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 122609640030264) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 945863679390810148) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 1134990677302771728) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 122604673761288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 990902981514461258) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 1098993765584617528) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 7046766601) (lf 7896071238244798824472) (lf 7046766601) (lf 7046766601)) (node (lf 7852466259) (lf 1004411578487455764) (lf 7852466259) (lf 7852466259)) (node (lf 66528306077753) (lf 7453331357280361742344) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 981891931620196380) (lf 10134659219) (lf 10134659219)) (node (lf 16443220147) (lf 7084387486198430908456) (lf 16443220147) (lf 16443220147)) (node (lf 120410684874907) (lf 1004413778718703654) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513899808129212) (lf 1044916484390191124) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1946378251) (lf 963877535526600768) (lf 1946378251) (lf 1946378251)) (node (lf 16980091067) (lf 102261024473146) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 1044940129527726140) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 1098997064119549988) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 1134999473395925008) (lf 2214830097) (lf 2214830097)) (node (lf 1777861) (lf 990866691188293640) (lf 1777861) (lf 1777861)) (node (lf 1941733) (lf 1044950569250971730) (lf 1941733) (lf 1941733)) (node (lf 3342667) (lf 9002956967253887303740) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 9002956971651933814852) (lf 155659)) (node (lf 1315073083908046852) (lf 1135012667535654928) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 15772377291) (lf 860285394758287372) (lf 15772377291) (lf 15772377291)) (node (lf 16577896691) (lf 1062970471157170268) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033271307) (lf 102265520603152) (lf 5033271307) (lf 5033271307)) (node (lf 12684976269) (lf 756690505747988508) (lf 12684976269) (lf 12684976269)) (node (lf 12544308438262711091220) (lf 105014500835364) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1153058410180968664) (lf 9003001974662858768392) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10537312389) (lf 1116999921246863400) (lf 10537312389) (lf 10537312389)) (node (lf 1107989974220161174) (lf 1134999473396383784) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353181) (lf 972882534281707562) (lf 16980353181) (lf 16980353181)) (node (lf 2023647) (lf 8560262109091584475156) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 117655261069347) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 119853210615886) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1044942872669577284) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 7969876238833885413418) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3178861) (lf 9003002010946742485066) (lf 872488965)) (node (lf 127004935774343) (lf 702645111196188696) (lf 127004935774343) (lf 127004935774343)) (node (lf 1941725) (lf 972882532268441612) (lf 1941725) (lf 1941725)) (node (lf 16712114419) (lf 666607514057605128) (lf 16712114419) (lf 16712114419))) (node (node (lf 1206980094371930116) (lf 138551552344080) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 131403384971407) (lf 9150422815860589019164) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 111057050353700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 7748515293456293724172) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 95668451278894) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 864786793483468846) (lf 1531963) (lf 1531963)) (node (lf 827459) (lf 1044940128856637490) (lf 827459) (lf 827459)) (node (lf 17249050873) (lf 111055640920100) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414155484147122316) (lf 1135043458626453624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 860264503768612872) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 990900776048754758) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277113) (lf 1044938474622779448) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1543577607) (lf 3244411) (lf 1543577607) (lf 1543577607)) (node (lf 7046766631) (lf 783709904489005080) (lf 7046766631) (lf 7046766631)) (node (lf 7718264915) (lf 860278798225293332) (lf 7718264915) (lf 7718264915)) (node (lf 16712130791) (lf 8560036922513145774088) (lf 16712130791) (lf 16712130791))) (node (node (lf 95667109314694) (lf 1116999920173121560) (lf 95667109314694) (lf 95667109314694)) (node (lf 1466419) (lf 783718700582027304) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 134148203995172) (lf 16711884953) (lf 16711884953)) (node (lf 139105067245805) (lf 7748380189865518874644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119307280507029) (lf 1116999922186387510) (lf 119307280507029) (lf 119307280507029)) (node (lf 35738222026781) (lf 864791191529979958) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 127556167467064) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 1062957271447273508) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 864776894657298448) (lf 1269911) (lf 1269911)) (node (lf 14430036103) (lf 1004410478170505224) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 1044946171204460618) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 1044956066809086008) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666230281) (lf 107214597963811) (lf 22541666230281) (lf 22541666230281)) (node (lf 15570641062) (lf 9298023787849274884120) (lf 15570641062) (lf 15570641062)) (node (lf 6241804309) (lf 945860935041040404) (lf 6241804309) (lf 6241804309)) (node (lf 113643749955258445950812216) (lf 8707709954294892953608) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 1116999920441557020) (lf 12013723795) (lf 12013723795)) (node (lf 16376103090) (lf 9297996775047603634216) (lf 16376103090) (lf 16376103090)) (node (lf 9224371956933029609626) (lf 1004421475300212774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 7453331363877431509012) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 105560632983587) (lf 6107389979) (lf 6107389979)) (node (lf 16980123837) (lf 1135009369001164858) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 891820484734795844) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 1062977062656868388) (lf 3359007) (lf 3359007))) (node (node (lf 4362346521) (lf 963865983540641808) (lf 4362346521) (lf 4362346521)) (node (lf 14564237449) (lf 1062954524547579912) (lf 14564237449) (lf 14564237449)) (node (lf 7584211023) (lf 1098993765584617535) (lf 7584211023) (lf 7584211023)) (node (lf 3195219) (lf 9002983988851651575868) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 9002983993249698086980) (lf 1204357)) (node (lf 1315106069256880132) (lf 1117010363385823248) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1810635) (lf 846753702135431180) (lf 1810635) (lf 1810635)) (node (lf 16577880275) (lf 1099000919389798492) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 105557613084688) (lf 11476770955) (lf 11476770955)) (node (lf 12617859212) (lf 6715398554930970476572) (lf 12617859212) (lf 12617859212)) (node (lf 65426781003847) (lf 122607492284452) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389615707) (lf 7969660049559096819724) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838675991) (lf 819750800632234030) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558553) (lf 6863008546213539004462) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 1062954526829281322) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 9003074038853966594068) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736230924) (lf 1135024766928781398) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8657575993) (lf 981902372954128470) (lf 8657575993) (lf 8657575993)) (node (lf 66528037642343) (lf 1062972120760156228) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162419) (lf 882803388063350834) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 9002984000946279481426) (lf 1409392645)) (node (lf 6715398561535624495238) (lf 6715371531134182948888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832672909) (lf 990868890211549196) (lf 14832672909) (lf 14832672909)) (node (lf 16712114405) (lf 7748299118475156291592) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537246853) (lf 878297595049787416) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664227982) (lf 9298023790048298139676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973401625) (lf 118760074313764) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 9002893890470824935436) (lf 2072701) (lf 2072701))) (node (node (lf 31337759301653) (lf 1116999921649516590) (lf 31337759301653) (lf 31337759301653)) (node (lf 94902964506261946789871642) (lf 963865985285799982) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106994141370981130044981282) (lf 103360468844600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 127550328602660) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 819738698689216528) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 1004384089891045384) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 1062958370959122502) (lf 1925227) (lf 1925227)) (node (lf 3277117) (lf 972885277557686328) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 3825541157) (lf 6863008534118911098904) (lf 3825541157) (lf 3825541157)) (node (lf 133605092909203) (lf 105013293023252) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 882780298319167496) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140957193) (lf 783715955829489692) (lf 1140957193) (lf 1140957193)) (node (lf 11289920815357025861650) (lf 6863008542915004121128) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978123) (lf 105014500982822) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224719069) (lf 7748434233061047418900) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 720660063086346376) (lf 963877535123947578) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1423172670715281436) (lf 100063075106870) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1876069) (lf 134155384815672) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 972888576092618788) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 819747494782369808) (lf 1237135) (lf 1237135)) (node (lf 15637995717) (lf 909832137216704520) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314408036) (lf 1098989367538212938) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227975) (lf 7969876248729490063420) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061028098951421958) (lf 13087014947) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15570641032) (lf 9150548914451132366872) (lf 15570641032) (lf 15570641032)) (node (lf 6241853509) (lf 972858889748545556) (lf 6241853509) (lf 6241853509)) (node (lf 136905775554793) (lf 7969876220142187741192) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 864783491727163427) (lf 14161436819) (lf 14161436819)) (node (lf 16376103060) (lf 864783493874843688) (lf 16376103060) (lf 16376103060)) (node (lf 68725987057755) (lf 1044926379995160614) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 8707709960891962720276) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 1116998271643877440) (lf 14698127515) (lf 14698127515)) (node (lf 1548445) (lf 963875879816708160) (lf 1548445) (lf 1548445)) (node (lf 1099008067021611204) (lf 1004413780731969604) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522847) (lf 7748515307749944885286) (lf 3522847) (lf 3522847))) (node (node (lf 6510092321) (lf 1135002771930857488) (lf 6510092321) (lf 6510092321)) (node (lf 1908873) (lf 1098953083654496264) (lf 1908873) (lf 1908873)) (node (lf 7449927727) (lf 990910671653404760) (lf 7449927727) (lf 7449927727)) (node (lf 3408215) (lf 9003056046445689634876) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 8707908145663846449220) (lf 1204359)) (node (lf 88859811120685952419553314) (lf 136347495694352) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906463941) (lf 891817738975625228) (lf 15906463941) (lf 15906463941)) (node (lf 16309182643) (lf 1099005860212703327) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 119857706909712) (lf 13624500363) (lf 13624500363)) (node (lf 129754989936780) (lf 783712104586002460) (lf 129754989936780) (lf 129754989936780)) (node (lf 103367511432038939215052822) (lf 103360468844580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255135803) (lf 972854491231846412) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893331) (lf 864786796906020910) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136281) (lf 9150404811357684154414) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695256) (lf 882803389875388466) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067553) (lf 909820588183601188) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 1135026965952036954) (lf 121506840682645) (lf 121506840682645)) (node (lf 1153027620231151776) (lf 1117010363386036310) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282160193960349040680) (lf 909835989198389318) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 7748515314347014651954) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 9003056058540317540434) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 756688306724732952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 1044957718492545036) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147507) (lf 74770549080072) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973579) (lf 878307490654584856) (lf 1140973579) (lf 1140973579)) (node (lf 7583686697) (lf 9298140883638609985564) (lf 7583686697) (lf 7583686697)) (node (lf 8120967257) (lf 120952655151140) (lf 8120967257) (lf 8120967257)) (node (lf 68727329366077) (lf 882786895388770324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48932092846101) (lf 864791194952532022) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124557991190806554) (lf 1135002771931267118) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 108864469516344) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 972880879511109668) (lf 3252619) (lf 3252619))) (node (node (lf 516119) (lf 981868287690473488) (lf 516119) (lf 516119)) (node (lf 1630279) (lf 1004393985495842824) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 1004418179181199434) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 1098986069003108408) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 9150404799263056248856) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089990970752647314) (lf 882786897200971796) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2039929) (lf 990866690986672136) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 878304192388087836) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 819747497601056808) (lf 12550824083) (lf 12550824083)) (node (lf 104575551798932480008470554) (lf 1004410480183771174) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139104664395965) (lf 891794094777892884) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 972865490711134344) (lf 107214866874426) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12953559227) (lf 864793388271534138) (lf 12953559227) (lf 12953559227)) (node (lf 7047258149) (lf 945860937725395004) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 1098993765584617508) (lf 3293461) (lf 3293461))) (node (node (lf 1826959) (lf 981877083783626768) (lf 1826959) (lf 1826959)) (node (lf 1630345) (lf 1004418174752014344) (lf 1630345) (lf 1630345)) (node (lf 16980484331) (lf 990907379560972370) (lf 16980484331) (lf 16980484331)) (node (lf 3162443) (lf 8117459208518689669180) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11342520455) (lf 107212852920336) (lf 11342520455) (lf 11342520455)) (node (lf 12550791339) (lf 1116976278525575192) (lf 12550791339) (lf 12550791339)) (node (lf 5973254165) (lf 1044940126843371540) (lf 5973254165) (lf 5973254165)) (node (lf 141303956283609) (lf 9002893888271801679880) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1946361877) (lf 107213658636328) (lf 1946361877) (lf 1946361877)) (node (lf 65424633258007) (lf 92366493564968) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718605853) (lf 860285396771553322) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 8560172037099036901396) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 119859854393422) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 105560633245760) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 972885277557686335) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 9002956955159259398182) (lf 3260709) (lf 3260709))) (node (node (lf 105563922071704) (lf 864793387331960848) (lf 105563922071704) (lf 105563922071704)) (node (lf 58829979639883) (lf 1004384090159480844) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407344877742) (lf 1062968272133914712) (lf 131407344877742) (lf 131407344877742)) (node (lf 3178841) (lf 8117459212916736180292) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p29844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x437e1c590dea1f30ed487c512183ea42f2862c5bf2189118630f8460842f159410b41b1870606c2850c3a921410ace1c782b285730e3c15c44e98a3613a2209c3b308250c361c6830c86230e341884313871a0c4a22cc3b508b10d2e1c5834a868b0e2c1a2434387160d0a11ec209047908e61048238847f082411f445b876a116a11bc209046d12be28e84ae895b147425644ab8a3a12aa185c38d06150c3e1c6830e85c70834171428d84160a3222fc3b508bd129e28e84a689531474254439d87120e721cdc389073513c628d84f089db146c27644eb8a3613aa277c51b09dd0f461d883d0a1fb132c89050eb876a43aa2a9c55321f90dd60fd8374a0fb147483e5083871a420a898c147225f20443b1c8450ec50ad611b823d0b160ad23b8c77103851fee40b87fa8f4b21143d2512d84fe0d0a768c175034d3b367668ed0a25707f41d0468f80b61a3a1e8c0670b220f42894c0cd019600aa893c547004208ea892c38d0ca6048c18751238a261cb42914f778e5a130428180ff14b242a488f4ecf9d9e119c240847d1df13b3e767847508e23bea767cf070912401a22ec3b508b93b367668ecf09123dda766c47508e23b32890c1251ef5447e0f4834f0fef05a40c841b58e4a145c88c844b100a201c42f8855101a1fdc86181b50939447639284bf0a06296488dc1eb103206443b6c7c70ed944660b7869f0896138288bc6a90689437686e8f471d7e11bc7a545278a26149a88ac4bf096a2c02539c4c3097e12d45395041a0263c3c2429040a2270e34091830aa223144c39290c30cda443e4088843908a210a52cc51303d6140c2914a3794b2443c51d8319146d443e192831f15b12966193831d06462962459d10f11660c9447e510f864e0c8c45f510d95e6112c57a510b96f2112c5be51098b0e16d2883c05b008a0222882c7970f912b8e781901708d2403a22ec61f08b9297e5718a5ea20705cc05881a69ef7147432c83cd09593b467688f7f08e63dea880cc8d1be611cc6ce445d81ee1172487c90f12f20c8446750ff82d6112c26f50fd8a8e008411e434787160d1a5a8c1c5039e055a3c9c5bb011a14dc13d88230f761e4a571cb5106420c5c5714b5195f60c6c5a850fb839a076c0ab4a5f94be290c18a8a6ca1f303b422f50f78036008404450f5808a0444879c01f011143c6878846b08c63d22878cf5908ee3d1a877c51d09a143b602d823ca1d7146c28e8458a1d3163c2c58716a1cf09fc1a242d5840e0b52872c1f902ad438e1628b30a1c30ed4076845ca1bf1aa41a350dda1ba3b042358ec4a1bb12142398f5aa1b70ed422e50d98af6014c2d0807521af20ac3a7c80b0e9d4356104858704710e7e1c481fd06de0e7a1a4c38b0691434e1c586a906910ade1c782b6a1a30e240fd839aa19f15742d050cd93aa276c16189e2a1970acc751c5fd0bf6155274bc3d107f53a4674b8143027a3a4274bcea302763a5a864c7050df61a32863c71d0d914316102809104f91f3e40587ce9d1f07140e7815e8ebf202c3af4e819d023a3c2388e78a0cb164483250c3897e148a860c7310dcd0dd61ba8731074142fe3908398a17b144c3948524a1770e9c2b183b8904f158441350b9828604f476e50b7812209ea3cbc84b0f2d42d615f82c913d905860b085690aca408a0b0cf4f0ac23d420aec15d038e0582230c0f708c10c061c28300a16700d41dc807121631d2c3e550af806a0ee2856c3b100c20f423cac85f0f2942ae2898525031e42a6407876990aa1da2352c12502bd1a8e35286a30aa908ee104823aa0cb082483243a387121ccc1d150a787120e8a852c7c3102b205c40a50a3808e41c401541b18d3e05bc19d41af835e07140d842158abe0852850c57f00aa0f2284fc21300e642763bd874b909a1d2a347c06707f51a2e34786fd0d15426e844877ca133098410948338d7a176a39fc73f1066176284bc7390f91425630185d8842f080401c8216a12716e42ec50918402085a847c1f902b542361dc85db21171f34844c83f1065421e301859ea10b096c10950838cba04bc18747df8fbe212c3e45081885a3a8a83fc7df10961de283ec65d025e12aa83dc1eb0386148c3b7885f101941e63ef884b0ea5211e33b867d0e2d1d963b28817108d1a0e0e481c7056e1c34188467b8cf61a0c38b50778b72176a83ac5330b4141ce2aa85ff0c221c5a838c0e901ce0782375c38f05691ba637486fb0dd541be09181568fb7202c3ed47d390961f7a39cc7390fa541b63e9884b10493c7e2dd85b91e3d1e2e425878a9f1b001c00185bb04f5209e35f85da8fe304940f0479d8b7616e47c6473d8e7a209a3a0c7410f391f5639e87d48fcb1f8c41f87f08f0f1e1c42687988e8b1d143c842b1871e0ac23a2c7450fc91e363c3884d0f1941ae391866e8f0b212c3c2478f8f3620fc3c7475d902620f43ae5069825204b401550678256049c015411f8242047c01543a187120e82832c0670479418e3d8885f10a1418626084bf14ef12cc53b505f838e073c0d6505d83f2048c0af505b841200842a3823ea0b307240e881ac8427080410950558e061bec0ba8346924341544ba8899058a248282ad05512660b04454505785860b344f5505585860b34444505380be018c0f0505185860b344fa504f82460572784c46508ee3c22826c1f70731) (ReplayFast.packedGroup 6 0xfbc66e4ce187c6433c2bd8ce0a41f0fb466e520d87da33b2905c3f119b948263c0874f058201e2903c61321f148161c6838f2407016c11b51e1897a4782900c3830d32207a8e1c1c903a2470a8ffc7a30f7947f61058209056547ee22b84ae8c33187430c51f98d321b2a8d3c02b2252469a8fbc03d041d47d637582b7050608a42aa51f388620a828bdc0c922f547160fa80c5238a149a8f8c1fd073547be019825d0ad247b603a91eba13a084a8ddc71f237547a60b486990675479e38f84f70a494796325811d0605478e2828192a3c3045c321849ca3bf0b3c31182f49cc3398413382591e6d3986730825b1c7d1ea63d48818a3bb419c01582db061d428e04b820b2145446688c8522a39f0c7c8e751db863e04543228302a3b307ac281862910cd475e09784aea2bf07c48af51d58d2e45128e9c1f102914746321866ea39f04548e6c72503e213148af4b6b8d321a5c5b551b589fe102a05bc0b7021e06ba3dfc11d23691ece3d987bea397033411882b6a167144c25d81172166149a8e4c0510445471e15881d7062546b68d68190a38b11143f5c7eb1025470e05d81a6a37b14040f891bca38304bc25651bf824a12b28dec4c12377148c85a86c8a28b1c7c8a251b9a2520ada8dbc3b5076613aa8dac64b060146ce208817f09dd46c685391af8dfa1bfc8cf51ad8ed61ed28d5c06f029546a63b686c8a34f0a0437551a587061ec43a3833b0226468e167830ea34305ac270519d844a0acc158870d2339467e11282b7233b075c188518586be46128cdc7d10771466639e87caa32f01ac10c859504e94656260912280af011402b802aa327015c0445191a16a148a0a5c1eb098203fc0a58a58a31f1da40c9518d8ff220428c5c0ff031d4626403880ea30f1dac3e15185a2ce09fc1d081c5039245928c1c7072299458e13c817382d2458a0b8c17102e600aa8b1c35322c5052e897814aa3031bf438286e6a2ff1d6c41a517d8caa1c5a8bdc5f90889186630c8716a2f316848bbc73d0ef545d637f82b6a2e71f0c8b8c8150a4d45be39b87792121434e13f914d03a2434a8b6c169069e064a8b5c1e722d217de1a985f6a2d3141438f8524a2cf09fc37d86ff069207448a65165a29a1c1c1a451638d320cf23f8c51d0fe1458641b87be82070424081802aa2bf149c8978148a16f1ca485b9120a2bb1cf4418515b80d6086413851598f061f428abd067062145560648446a2a71acc27851518c96047424f45f78d3205a41c185050e3e07ac289880d101e1ec43b48837067a0cec0c881930d961b24487808d0b76182c06f85d9105e1e2c3cb881b04f60b5432485f7103d453e091830ea1ff17bc87f514d84fe1baa3b6c76d10b5452e0b7869f0679452613c829aa28f048c1885145a16e14928a1c587047545060bb84eea27f17bc222513d8aca44ee10b9139a136176a896c1eb225944de0c086b309dd44d607f8190a2671c34256512da24244668548192a223429429250ff818a1112873c6a709dd432e0b5869708961382861c69709c142fe0eb815ea16f1b2c85ac837101d1dd61dc87cf0ee942ce3a3880ca15f07ec853405780ae01640f050ab8e861dd2846c56d0b6941ee0fe90a6a09b070c4114ae3803a022252fc71f146f1414291490f8d9215843654793840a1e4a459c51320f50e9e1d3908c856b082415a41b58c8606d2433c4bf222121961c790ca90c707ac8554861874e42ca42fcecf15c5217628a90fe90ab1c9486148338ac220ca429c38b2259213628a9118909722cc4874845871e439a41fca3714bd20f616590b4902f0e0485f480b874e42ba404c5bf216d1a0e0e58682842b080410a42d1840e0b42107c201041d09f6102827c84f7081413d440d87561032292c5130a490f0e1d483c287930ea41e44303870a0c0a111c2030445087e101821e8443080c110421d84060872204c3ab08110ce61c1833885530e1c15442118402084216bc20705ad0b4e10382d28f8f0e04826439987020e621dcc3a707710f161d483c4878f0ea41e343cb87520f2a228c3ad08a1137e28a84de888b146422247738f8e1dca3e2c7c70f891ea63e387a88387205c0e1476b902e1daa3f6c8170fd91eee40b880880231eec00847b98f761ee23c1c7bb0f051d6e3dd875a8ea31eec3a847a18f761e823a1c80b0e851d664058758907720f441d47eb907a1faa3fac8450fe91fe642287f8906f2154429480790aa201a3f9c8550fe51ece42a87b2903f217c40f474790be1d1a402c85f10091fa642f87e88f63217c3d847a390be1e8a400c83710011ede41b87b68f5f20dc3d746a1907e1a823f1c83f0fc51d5e41f87568f5b21343d6481b9096206a39bc84b0e6d1be643386f8909f218437c482390ca1be2410c8630df1207e42e86f88d43213c3504537903e14da40ec81d0a6d206e40d85368eef208c29b4775904214da0e1c77503851dce3bb81c28edf1dcc0e147478ede070a008c74700211d0e3a180108e771cec00847378e6e004219fc383067d0cde1c1833686770e0c19d433d87060cf2270c51509c1126e28b849a893b145c24e449f8a2e127a221c5190885110628c8440888f146422344078756101a205c3ab081510161d584048a47144c291451f8a26147a290c5130a413c2623f8f08a24707dc89151178716445a876c20921d9)) (q (ReplayFast.packedGroup 6 0x1d418f90cea4172fec9058c1e98c701cc03c80530276318a69fcd3f1822014c913524da49a157c2ae8ca0a49b36342b58cc2a4970e2c1c6924981d60b8a923c11723a249063b28146a47f313c65392050482485c33583f5196d48f60aa81a3022148de2398489090a32cc6668cbd0c2648d62b986db0c75483e020920f042548be0298074a45b00f409d825d23d9489e06b8072a423184c870520f8ef61cf490b520da0ea084a905c053241304ec03a51b5812e0a328bcc08d01512f46627838d071e15e42bd823f00b62f428b8c543047d41d63c087cf101533ee1c5838f19f3173c04f828c99eb00cc10a4cf1806600c462447a7a2e21e9a676c2ed0dbe18ea674cc1f18c6061c6d64ce5847e15141714ce18abe45e410a4cdd897a13145094cdb942e271425d8a1e99af1f5439d4cd5936e0c644dd4cd38c1a206a647c7430f01313e1c6838f180f1644033823e8baf38145f08c751a9232dc09d91ee83131594848909b20ed04060808cdd19a633c46478189180e00e42eb87790f021df43e98759211210ac20a8cf919ca15949139077011e46d405645d7991e0624603810119ba085c9174189a46e04066698cf10202313c0c484830bad2ade2b58041156d334e0c48c8f085210bc218841719ba33e46038ce50ad601049138217011e1e043be8759211202a416685d88ebf050c03a45d799f60bac91a8cd686b7023c3c742738af60f0a080c10119f6122466e848719a5040691e8c8f007a33541398cf1090a11ec66e8ced07de0d6c3c0875f0202061c2168c0684e709cc2ab857519ba175c3c087cf191e00f41dc427399ae336c2eb877b0e7a335407c8c8f085233742398ce90c2648c417686df248e18ec67a865f04be33841394bbd812216fc2054273991e335c67a825f007a03e40c481d903960e3c5de815704e6482451a4cdb99da11fc66d4cd581f2335c09d813f177a33b41f78cdd090a11cc6788ce919aa48c41764cd583120c94190923d191e175c36f87790ef6483c3cb873d19ea33542af907499ab06241738cd719aa0c5c16a45d7991e00f4905909086b72ef4647825923ed06262eb835b031233c4242847b242106260c48cdb88523372669c42919e10626647818919ea157c2eb803d156f487c84845d78bae313a3c7c7810eb202b22ebcc8f031233d42af838b071a0e2466b825f04221df48448ab705d60ba466d8cd50f1e197c3358ced241a2b9c41f8331021605546698a8b06a648b41498cf90c06489c2eb523396320c7c525478f8f1e323c0c48cf519ae097c1c58389241a2b9a3c7cab705d2335466b8c8f031233d412f82eb19b60e241988cd30f1e18d49068afd06a62a2c57c81cb03a6180c67c8293085e06b2906c18904dd1e3e647818919ea335c12f83890f1d2ade647818919ea335c12f87030e220e2467d86870cce1e3e1378afa86b7062467a8c8f177a098407c81d903960e2466b827302ae48ca0c4c18906b6323c2b28cf90ad633743c78ab7086a33c255bcc8f0aca33e42b58cdd030e10e4603435b991e06242b28cf90ad633743c780f90396074c1ad8ab7241a10e40d4520d991e0624905c56b19ba159421a8cf8956f323c2b28cf90ad633741c48ab7086a0e24678850115610d6e64781890aca17a467c4189991e1e3c01e90910efe1edc9068cfb247e482c0c4835b06f2336a0c4cc8f007a42443be90892492336c0c48cf10db64902924c6dd248333e491385daa47f1adc905d20d19f6323c3c7803d21221dfc3d787810ebe48f491f8ced24164904080523f8f1e483491f8cfaa48f15bc23f847319da33a4922c6812487184c31d520f8ade482c9078ceca41704f423f920b177949062b7878f191e03fc66b924119da11a423f8ce919ba184c31d865f065a09741f88bbca4831e3c91fc56f241f1a0431d861319d211cc907520d8f1e122466e8481241948f607080df19d23354918c38b071a485607b861f05c51e3e6478c4f0f1e0bac66b8cfb0ad2485467c922704ae08443be90890bb6313c3c782eb19f648c4603921519f21af491f523181460fdc91651498146452290ad2410f1e0bac67d8c8f0ad2335c848877f0f5e485414a837704ae0cb4099922d008a0444076923119d148b666b826d245948563c782eb19f618a41758cfb19ae19a46768c8f071a0e241bc8b5304ae0c7c57e921514dd1e3e3c7923d19a9490664780390082301c21c8cdca47b0e2c1c680eb05c6187c67482e919f648c623884672461489e2dd922719a51e3e647878f19f2159466d8cd704ae08443be9089247a0a6491385db0d8648fe2188cf0a47b0a843c7ccdb191e0e2c1c7878f05261714603828d0072022c91f87810eb248f291fcc8f041e095c66b523d991e00e4056818b085e33c2862c20f244a02a23c7ccdb191e334c1988297087233742b5804121221de43c590c4800b000c002827d0f1e0b5a91dc5650bb148e65c2831f169d4316862842719c948de2168cdca46b0e4c66d5233827628ea918d20f19d948be2158cf8a4234844676522d980e0e245de80d704c6276a915c559212948a604680aca44f0e2c1c785b70b720a3404f8ce4a44b1d5c3be5223a43e084a910c215243f1e0490ec7cf0771486e30182110efa1dec844873d0bb214c42ce52198af6014c1e452178af6433a90ac15504d9484e25090e0a423) (ReplayFast.packedGroup 6 0x364c84a85bb0b72495a055cc3b02020e341c78be100b608fc2bc852f01562fac70c856504022aa46278db30752481412082110ef2206c2a28543071634bc91882e31bca008c304828d1c3a0b9c14c4c3b81562fac70c8aa90a5e15940808be1240a0904108877d2112176c35b838d071e016c11f85790402313c6d983a90ef2206c2a285390e061c443058e1d18761a3431d4c3b87ea2f825f5cbeb0a5e02ac02080391b1a10e461d4beb82022f849028241015614bc107878117d61f3c61d8ced087243325f5c0ab17d63454046852f00721de43c087d30eb202b420c842f1b9a38242df84fd08152fae080838d071e2f8402d823f0a8602ac90282410a5e0e2c148828d0526359c0458c3b0072083c3c08759015a062c2178e0897c302ac5f58be119da45746c68f1f0fa21e0c297803319e145762168be099db14bc055924d0aca10e470c4be1815633b470c8be1015610ac9264be1815633b470c852f17d600cc84880ab0f021f3c5f08f1f8a5e00cc1dc4ced815630ec2978beb006615945548ced1b9a023c78f87790f021df43e987590f9e422420580ad0bb613fc7048429219b0ee46c64f1f842e14ba676c0ab0a5e30ec2b28beb006633ec68a8ced19e309641094ced811a1e043ac8cad81ae02a2554c5bb0b72345467d8dcc8a5f32b42978aa9180200ec1f58ca0995b2aa42978bb9005e3002653d22b0b7616e46764aa9955214bc9308cf0955333c40809205155202ac66186030ab20e341c7805b047e15e42a28c4f194e090429780090002001c01f8c490b3e209439e8739079212448708cb3089a11ac40e8cbd0b7210946564aa9998e10cc5544d55904a167a554c52f198e300401d8aa88d7b1af401a802f18311af65e5803b175d14be35e852f19e310b465047558eaa1d2c0394ced981a33ec6124bb58af6167a35ecbb5198e0a6c0558cc30c061af412080ab198604046278ca719f632b42dc85590af6318e2cf915d0bb12f862158d8c97af2f2c0298d6c976b14bc554c42b19411af6080852f01563284902842d1772330c92a838f0712099c866452f876e02ac080852f249a330c1dc87cb0e7a48fc64c45d7858a0b34525452f876e02ac0808c4f249a330c6538bb90af6014c133880b0fa21f2c3a8873d00e6167c92a86030866331a055c0ab0a5e31241f48ca1091233b2297c0ab02020e341c78587047e013486a824104d62aa42eb856b041e1e04297874f18ba2ed462b83ed0ebe31d2297c10101560e341c790d50bae15a435e85650ad614bc1358aa90402161c11f801f009a09043bc878117c2318c5e58bef0e6e10e420f8baf011e2f5a5f0c74f24111af61c6838f21aa09041358bc50d7a42748fb45d7871a04041c790d504d602ac55482410bae084a554c03d19e22ed22ebc5d7015604041c6838f0b0e08fc00f90d504d6313c0ec87110f021f3c5548bb517ea00f41dc8bcb07da12b45f0846917ba34fe30990da98c7037c070925b17812aa63c087cf1016040405587810e9e1af41c6838f21aa33c42c3823f009a0904627922d18c6317406b842d24151af61c6838f21aa33c41208c4f24a22aa22ebc0ab071a04041c790d504821af4678821301561af43c087cf10161d3c1c68101071e43546788241189e175c554cd39085a34fa2ebc5d70d7a02ac080838d071e161c11f804d245a31722ebc6bd015604041c6838f0b0e08fc02690d504d6188c1f68d550bad1af60558101071a0e3c86a826b176a12241f48bca81570e34080838f21aa090413580ab155215a41f486bd1796498491146bd955200cc1f480ab0ad204041c6838f0b0e08fc02690d50482084c3c0877d0e9e1f3c84480731016035c60c8433083610c46c98d731b0e1af483b4d55828647ba554c0ab02020e341c78587047e013486a824104d62aa464e8d5507d232826aacbb90ace49841dc87d10ea201cc92a8433083610c41478cc7197a3c7c35e83a6955332645dc839315520fb4650856724c20ee43e8875100e6498c92a4aa999322ee431181d90e06072c388838902be1a2465b8669028629b23dbc6c3031102ae1f480aa86b335541748d18815f0e2c1c79252815702bc080838d071e161c11f801d21aa0904135838b19422f2c69c8d9900660ba468e820f0f021dfc3be87590f6e42241758d59072602ac9298aa924760d6421984311b261b0c6c3523b87160e3c19883531a060a3414985b71b2615942ed4aa987160e3c1c48aa915320cc44e78d03058a0a3414985b72476364a055c183015602ec60c40ab81ae496405540af815e15ac1c68101071e435413592610482488a057c38d02020e3c86a826b24c2161c11f804d04820e2c1c48bb9193233349329255180201cc3a687510eae1f444058563198e0bac64e839313fe02bc1a985e9141d499693282eb193949961c68101071e4354135926124c7106c2188433195a32f466385b90ac61b0c1d35261808200d45dc525f8c26155292ec54b0519496e1c5838d24620b8c30a8df0a48b0bb4179856f0dbe4912676cc49199a15bc242847f08e632f465b8cb30d0248c43098ceca4b3023404792579a0633ec6b9525581ae3002929c2a1052e17141465251871a0e3c86a826b178a3264020856b0b0e08fc026824118ae49443c08212a4a31d3c03a813d07e63522927c269006a1f443e587510e7a))) (q (q (ReplayFast.packedGroup 6 0x120c3148cb3196e32f407681a302220bbc0aa8bb904a20de40558219071a09b4572459d998e2f5c659860d01ca11ac16a8cbd0f36068c8448bdd05d632745518331192616745a5c53b0a9618ea551c38b071a0e245a38b4b06aa2a8a5eec5630d6e2f746498beb8b76176a5eec5630b3a16dc2ed4bd7998e1c2c38181d301da184c22f8431197a13bc67d8c9317ae0bac3734bd787160e341758c9d0d860cc45a54bd1989211cc244848508fe32cc6668cbd196e2f4436f82ec97a3184c64a80ab05f608641c6838f0c76491429d8cc30b3a2f061298c9304de0a9456441018cbe040491b8c4882033254080829505dd04060808c9301560bec1c5838d07120bac64e8a4786620e4c5a3452f87f209ba10ac21f0a660b52071d23101c63284659852f199a0ba410a452f81c63284918847119650d663c28220842b11cc62440e3a462038c2ab924d0ad615a42b28d791b32364c174861518ba11bc2348d871b021b6c29740e3a462038c10a8359148e30a42398bfa948f291c5e0923108e637925e0cbc1091248c45e2c47f08e6376c3408df09783010491880ab08e612142448df11bbe15bc30a863b1a8a1adc36d8245042637ac3be90890bb616dc2dd859d1a192eb612180aa948f315c055824510670104911452f8d0218ea10ec00b04390d6610a8c1918ba00f4055824304261df484483591a060a3c080859d1ab2364c2db84278bb61b0c2188d8686b302ac121803d246235e410987790f16080c13c82a5101235cc23a8d9905ce109c14c42158156492c2a582e506b2306469c824504221de43c5859d1a0602ac10182a50532202410a435985d248c41ac8c2908e231121acc0eb05d248c429783588e7f0c641928a468b3b0e2c1c791b48a5f011c2978df108ca11ac702923d1c2914be023847d08e2120c6ed923d1bbd0d66023804105ca03ac17492310b3a084c297877f0f5e0d6441984710906357c39f8dde906701042ce82130efe1ebc0238df11ad611ac70a873f834604440998393065916760558245048e2f12297c65f00820e341749231015608641c482130f021d3c1ac852f00a201d4099826d107d14be5ee847117e90d6691882cf06b211c46a240e381c601040558249244108562138d7281c702ac124821118321dec39e84331b26180c055857d0492165410c83890b3a038c6cc82e71ab234e4137839315f104061c5838f0b8a46d2071c6671a7102ae29780ab0abe2eb439f803301c6040410a87810f9e3c7c6768c188203038c297873f006601ac5d680ab0abe040462782150f021d3c3e78f1f17ae489a071c52f0e7e00cc5d680e30156157c215842d082a10a44198d31181e348469485b9011e084c3bc87810efa1f4c3ac90890ff920ce5d68429082a10b4215852f0e7e00cc05582010202313c1c5838d071e48c410a87790f021f4c3ac883324960b8c06d8023003e08fc2a1828d17822f441d5808f0e8602b40298ce897a314bc5d6842b085a105421492310e7e00cc0558101042a1de43e9838b071a20cc1718023071e007c11f8543051a2f0492587810eb2342c6e38cf118d120ce297873f00662eb40558101042a1df484487790fa648c42148415085a10ac1c5838d071e1514303854b0c2a08fc00e828d17822f445f58d0b1b8e37542dd883297a337ac6e88e0f1a2e023c2df8bd097d714bc3be90890f021d643bc87d30e7e00cc055855f0402040462783ab0b72023c20585db103602b427f857b1b592f066208c29184a30d460685b901222f4239fc101071a0e3c39f8bc1194e492c2a2823f00b62faa653c52f007200f40208c5d085a2fea5f7c08f17a313542054bc1978204042978bad015608543bd873d17a2157c8434bc1975a329c214842d085614bc05582150f021d645e08ce517de31047078cf1830e48a239fcbad01c614bc055855f19e21cfc9118d1c8e7f33c40718bad0a5e02ac2af842b082a084c6988d210efa180c2dc873e99e3038c2978041007234742168c0e97df038c080838d071e34c45f78c8500b6492c2a2823e9783038c080838b071a0e3c2a1854b047e007c02d82e317813396071810107160e341c78d311a2e2fbc146805b004633925f0c82d0f060842554c21106ff426c2ec40e381c610b45f0852f0156157c0808c4f06fe2eb41098aa90efa422491585bb0b72342467d8d9e975b02ac12d852e955302ac2bd837f17c214bc2af82130ef61cf484347fd881602b427f907686ff0dfc62080e317c214bc055855f04b6084c3c08759082a374404780a901ae0fac5f7437f8856038e5548be10a5e02ac2af82010202313c1bf8cf100d6098410987790f021dec39c874f0f9e1cf478f8bad1ada30645eb83a90af648bc92c83c900e616840f681170e6e034407180e50ee61ff48f04cf197c2329e29780ab0abe42445f0852f0156157c3c087cf07721dec39e810101562f44297855f179648141208d3907ea360433585a095532f8429780ab0abe04046538ced179648141208aa899db02ac297855f04c22aa6109877d211210cc5544ca797c214bc055855f210a14bc055855f243d30ee130821497c32f842978039008210ac2198c1897c30404055852f0abe2fac902824117c208425f5c52f006600e40208bcb085a2eba5f0c52f00720104055877d21122aa42168ca718812aa629780ab0abe) (ReplayFast.packedGroup 6 0xeac653859e875716e40478caa801300e42af9084800f13543fe83ab085e31bc01d8c3f0932001c2148d7c800f10a42ac803b0012000c0038d77192a16e484a882f0fa6206c227840a893310a46cb43ab89aa0eac2178cca85a71e5c16943ab8ffa13541d585d30146334424c82a0875713543fe8cb118de156461f8c9d085216e404783ab18de156428e83b91afa32543048603212a20bc3e9881b0816112c4c74c9d8b72023c28d87d10f9a1d6c64e4cab8a361e043be8759193b422405685db1923060c35b85108933069428d8498991315f42bd8c6d99220f4465547fd89aa31b42148c61007631bc2ae83b90f9a42242178c890b72425226ac4d50ffa31f46468c67993a120c6304c518a3a15f42bd8c5107a2319a64ecc8d07ce11e463c47fd89aa1ff464e83e7187e32cc23184791be532ce703846d1bb9329e28e857d0af6339c1e88da2993b1ff426a8c9d187e329c2418df2994f1ff426a846b193b30fc6ce846d1af9325628e857d0af6136666f83d11ae1135e26c84d72099324e28e8cef07a236aa641c51d19fa0f446de47fd89aa385c61f8de301461ff421d83e708ce37e23fec7fd0856362a3fecc3f08e2378a3abc51d0afa15ec3a6ccf307a236c226acc6f189e1d3426a8de31b16157401d84651bf20fd45f483b90fa21e0c84c8cc089ab1d5c04780a3087613543fe846b08c636141fa8c83179e00bc04780ad08d61d4c3ac87d30f022fbc2958ca50426097c69e47fd989e35f42ae803b19061ff226ac08f189e135427e8d7d0aba20a601d87fd815a1d6c8cd4757989e36fc6e5846b1aed1d366278c6f08560f9c1f583d30e9a36fc6e284631b951d366278c930e9a118c7018be51b561564017857b0eae20a4608474d9bda37745ef8da70ab200bc029857b192a1d5c3eb874d07911d5e3f187568e9b1d344148075097a16823abc7570ff932561308cb49927313c6fc8de31c262fa46d8855900a615ec24983c90e7220946084c838a36140c28385e917451ff6844808f0b721ff263fc2e9192d31be6418dfd18fe36442148c6f1c19320e63f83e71b2131be6378c4f08c637a263fcab7198931be6378d911c42324c641848118fd324e7108c3f1bd2119c63f4c8b8e4a148c642d10f0ce51dbe3fc876e98df3884244847118de320a63fc3e71bf91b7e1ec815e874f158c1d345cf8a36027c2e7841289331b7c288443f8932125c21f843d209931be61f8de898d345843634c538a3a146c6294c5d845a155262bd1eb00f131262328c2d187f147428d8c54984731246118c3e989f184c8754c23989e308a62ac0ed08b5314e1da8460989f096c6024c238aba0ee43e8878304263012605cc2307a2302a624c0411809311638f86cc98831acc0c08348986b08241374c298a2614043148855221e19ba612c36721bd307e8cc859e9823099c8434c0f99ba336a606c0550441300635384e897f70df41504bf5811e02a25eec17709e11026047840897af15ec02983c6881316e42044baf8af61682523c7210f660e623a0c7050dfa14ce31c86e28a5b19748eb44e3807200cc71542d1850a05f41a1421f81ca0b5c5d79090800b001429682110ef21e2c3cb821e800b0b4c00287410efe083a13ec4e321f1087e16982d10a6a003c13e421d8202038c0558a47043a347460c8c5d051e00f406f8d030a66087c152821497a30b545d7c7970ef1087e05582451a71085610a8779042614b429482d50f0e087a10ac7850f2e0852299c0e31a3a02ac17d8d3886570cac681421d948e040407180ab008215ac10e8c0f17f6037c60882fb048a084c3bc87850f2e0b54299822300a201545d78c1f07c611fc6174bc180460a3210ec0ab04320e3c147821d18aa33fc239848508fe348c6948d25052a34649228d31048a2f5c697421d8ad601040558bc117a20874242848308d611dc63f8c8b18de31d42b786130d0218ec35b86dd18ae321412285bb175b44e4109421d97822f4410e847308fe12245d68e151c12377c6fa856f0c261a045e2c3790c752eb65e0856b00822eb410987790f161e5c17980ab040608641c6838f0dbe0a944048bc51a9e09bc17d8ac8978b122423f847301be02ac2b78bdd178a351431d82fb0c0e0b525eed245084a370210ec56b008202ac14a909118ae32143bc82fb048a16ec152878b0f0a087413d4bd1815609242b5804104261de43c280ab0afa0a545e88595015608641c78d5117af09bc152860315a12f4605582fb054a087a5e0c28f015608641c68c5308e6121423f8d0d1a22343c92282951a02345468b826f05f609143018ae0977315ac0209090948f038c1764849827a01d23d0c7810f9e1e6e2b5804107711e663e288488b3b0b5c3d0877686570a94055410181c6328464c8c0102020cac659847308e231241758ccc8657040464a80ab05f608641c6838f06563124242847f197a32dc9228cc3051e2f02195c0ab04320e341c7804703420bac0768111199a0a3c23e8c93196e092c152815504da2b22080c101192a02ac17d838b071a0e2464e82ed05de0cac65983b501da184c22f859d148e324a2cec0470156086438581d3071a0e241058cfb012e13bc01581a304960e4c0888ad900f609b2195c0ab05f6183407282d50f321eb412583930655040632f8bd1008e040464a80ab05f61674666847108fa)) (q (ReplayFast.packedGroup 6 0x1c5a641c505216d30a625f8c28860319141804c7f84fe3102636c09701261baa628c5250fd6111a624c17709d9308e2e0856d0aa9304638a870d0a3a04b42568bf380c207825edc22b062123161318e609187230c4628554882712e42094bd18982140c7864b9ba0c229f483084b717352f0e06285ef088d2efe30a863a94ef1ccc83d498f8d520b641b38347039e0c2a416c469090211fc6ce8c4f1af91ff60b586068f9712cc42691890a411d5e0f581908c0f07ac0c9446183d245b2226c319062e29f2209c72523a10f5630582d487930f241ea8c4f082611346198ddd08521654003846f1bf11136230841307aa165422680f9000e10a461c444d8b2a1132230c4630c0e104e21683d587920eac1d483ef0b2a0f542ae8403000e2ffc3fe8c3f082611846198cbb1c0637746938201008218343ba85b70b72308c6e244618b2a100c5ff800707aa3124209859508062ffc61f83ab0ffa0f542ae83a907de106c230820100820ee43e487d10f961e0c39e8757105a097c6a38d431a36354c2dc8cd2905b0fbc28e9115219d1d5e120821288c3119465a44138b2a100c62843d588060f246c283ab0b2a2ffc3fe8ca5187e35f424983ab077e16541fd8d971b0a14741ea86031732130453a43d59b0a1c0428e870f0b2a1a3469e866b04be021c58243c98b2a0f241f383d51b2e100c3fe43d587920f9c65283ef07ea0f545e743c9879211843ab83f508251d5e2ae8595006a100c003920d1809104e2ca8413176511863ab825f08c11d5e1e4859508263052230c3c908c23012303cc4f0b2a104c61643c987560f24201855d0a3a16545ff8c3f196a351c020825f0426483c83a865f17be055426843c987920eac30382410806157428e859517fe1ff466580410426483c3c0865f0e9e13440998155245e2fca303c3c907561574380851d039a146c2ca840317fe1ff417582e91996354c1d08d330082097c886860d01ca084c907831917a111362018bfe87930f24132825b19350f261d58595080611ac5ff83c90a3600d40208bbb1982263c0d18756879315741d483ef0c0e20b439c83c9103608041038c7e879315741f7844d0c1a0f2402982e91786325c4c7865f241d20b63e483b88c0f15742db85b9184632c490782130cbe41d44c78bda88c31654209c0070807100c6278c11105a0eac20984611afa11bc2348d8b177e3612230cc4f007a157c23f847314ee3772209c403189e304401e855f082611cc6a3825f2445104e2018c4f105a35f423483f51b09100e41680f90a3a146c2018d9d08ea35f41da846105e5100e608803d0abe20b407c83ab07de147428d848908fe440467e8e07076a118422d90eb1a6a036c011801f0a8a181c2a584131bb231b416a82f9047a0904907865f09a2100c0438bf88807157c10083a900a642643bc87390e6e206c2018bd698db48743cf4c11905a302e6058ca509123342605cc0b189e32d253bcd4701f22f7c87d8a76981720b42398ca4977f2efc2ac842f1b2d2efe5e7803101f243ec69e8a77a1de09a409d865f21b120b621483e7105a313c53b8e17090237e253bc48708f6381a416c82d08f611bc6ee482d9bc611a46fc47af8e02147438790fb0d0e13423bfcc4f08f611bc1f38ddc87570eac28e8c6c87ab00cc2af8c11105a1e0c61d43ab94ee302c65987af177e00cc130855f0efe11cc2378c9309b20f541d54c0b9816313c6414c0b94ee1204649848907ce136628e84d894ef16540038c0b17fe147461f8cb314ee0f446448d7108d610c46d84c898b2a001c2168c0a94ef16545ff8c3f1966001c6058a7719be11ac2188cf294ef338c21b8cf307aa118c64943ab9ae236c421b841d086a302c6d18db90756084a3bfc48108d21dfa3d7c3df07ea324c1f58d710b2a1ebc5ff8c3f08ca32ca3d7c3df07ea0fac649847f1ae11dfe6418c4f19651d5e31a851087df15ec2be859507de324c3bf800718161ebc659846308ca1d5c21b8c948f5f16543bf8c3f17fd1dfe0ed81cd07de03e40ad857b0afa324c655813f0e1e1654380868d0cd629f428e8a7687df15f42bd877f18a60fbc6448cb308e632541ea87ae9967147467583d11b4d32261f7877f0b2a31461748bfe87df16541f78cb317fd0fbe380870f0b2a1a1c1f7851d01f243ec26843ef8efe314c2bd83e31b4e32cc1f78c5097ab097c10943ef88e60fbc64a477f996631443bf803d19111dfe3bf8c888f5f15ec6278da708e60f9c64a477f8afa15ec655825f0a52084c3bd873d0efe1ebc3c087cf0e9e32cc5ea8c51197a2efc09d90ef0cbe169419682cd00f132f629483ef077232525eac1db0e1e0c3c2bd857d0af243ec1f18ce3010e43b25dfc51d17aa0f445df4cb38afa15ec655859501f2322412f8007181632cc0208033192a0f541f78bd4996714a410987810f9e32cc2168c94996714a41dc4cab8a3a35041e88cd8994f098467a4c0b8a3a302a64ec24904c22efa644c51d1911308e28d809908252ffe626800717fe31bc611842d18c1308e2af804107721f443c19084931f055487747fd800e10cc611842b18391826072860d0b39167e0c580ac89ab46648674499899e057a003c0070832001c2e7844f81460a6a003cc6f09aa001c2af8039085e00243c087cf089e10a41dc8d96889f31bc2af803900121dec39e825b0c06) (ReplayFast.packedGroup 6 0x12e453a4b9fa452489c5cf923ea45348a4912923d0972299c1618a4ca44b131425e9224a453489c91f84bb24514956392872716fd1e663938798a4a30b0c0f781e91451427e019909ea473297418c8a6a96b72d6c91c4cfd8ac633f2926c063243d346e0fb924c96af2dfc68d8b56a49b07ac0f88a2ca4972f6c8ee52478b920a3291fd23f14fd49162e48298a4832e1c559835316c548fe53682c314a548f653d8a690586293a377d11b0ddd48ee53481e5156148de105829a98af159462b522996720b0c5bd5225a44a2cd26d6c1eb1b59487e38a87070e261bfc90f5227974a2e041618b3ca44b2e641618b76a447025404981e0a443132c8df521fa1d208fa90ec5810b1609d2907c2d9184a48360e7830ea41708fc1375209804604428ffc1d1069547be18f91eea32b03fc283871f098246528fdc32523f536ce6d98760a3f7130c3e051f589f205ac4594e3d8a0a38f466f51ef8e36079426180ff0c5241fa8f5c31f064a2d3a8f1c36519e9476e86c81b923ad33d61708cf480e701cc8e751d781fe4472886c31f2219475645f831f1281436e18f90daa38f082c104820d238d470616e91b088a7114c31051bd83ea149a6d9c16b0e8d1f0607f81ef06aa141c40b87c10f861d8c3b58db2a0ff0454322907ea3630c3c186812b047544360f89075221e44328d3d10f20e944362628725221942660e283a08f3f044c25743018a0e426207dc1f1185101ce26281f10a26191408a83850e4614142918811101a1d8c3d29201103e051c18091db0d2603ec01882d700a201cc3a7879ea33705d41b2919985b20d1a8cbc209041a0c32338d10f0ce146560f285231022203c3b187691b6736cc0a3519190a21b22427c517198e1a5c403c807109d45e62c085b4a2e7330c1a98169235945b639486290a0244bc33886f30c061b128b4c5450a9617fa8aec2e1068d44be38d86290cdd148628180ff0a4244bc0a24d879e22180c78748419b0e21028adc04702211e1e3c382d6a2631b8c21786e4a2370ed41d884a6a22308341da861f0aa91a0e8d882250d0544366ef91cf232e33fa880c2dd061d43e618c8cfea1d70b748a750db83e2131483a81491021436626081f101fe44c452c50cd8dfe1c348664f819f92096c79947db8d3e05bc27046758cea1f6a377d069095919d612d82431f0119c633a86ef0ce143363178688a197071c1d1436f86de0e72658c8c5196142ce0bb81a8a16318a436450ad810e09da852c1eb139d428628484ee9c4338842904e09895a3824253509b8d2e05ac84cc6c90edb1db40c85095a32247e268bc3251a2d393e12d82431c9d421e035915e9e3b099c12682591e3933760f88c290c521bcc66e508581fe0652286c50d228141fe920866ea0eb1314830c7250a4d3e3689885209e3f0b648414c45a3223112744c11d0939052608a8763108605241338cfe9cc3456c8e74e49a236149256ec115022e2b72721c1f103da278271ed0a90a45388685486069c3b12ec5824e1985c60bca70ac6ff0e1a1a1a3c4c7891819383e38f85010a452d6e192831716b5383628283551a293826094845e9c0708941374dfd822a457a6f8c2d9184937b608a83008e771d2c39d4deb89de13a40bd90da9bd31cb488887c69bcb1c946efc1f10f4d376639485269bab1ca428f47a7a3b613143d34dd18af63382686cd0d17693736322831f0ce533ce3948cf30a4d371e74386031d11315e0198c568ecb1d940a443cb8afe0f2a6e2c18102f2117a6dfcbe1176936f60978310906b0104109435986b21de23aec82f106a1e2c3c18f8d042503663ae80d8981b15fc60641b3807245e49128212832f41fc2054195832a06cc0cb4db982d244726d9c1b9032136b62828cbd2152065a6d5c3d1215a0ac26d3cba514fe2e7e25d8b9e9b470c745a74d9f95f20c645704d9184ca092c78e4d878f4647926b5c32714d5359e031823c9abf290457c831715c13546131824b1c79353e52084c11615351628486e09a5334a453f84c11749350e53684c1170134d6033823a9a6738f41278e489a6313144e14d2f9ec6180c7b24d1b8e4e07bc68d479987321e643394d29898612fc53d4d278c8a30a2691c645022a41323edcf63049e3c6a3c6c72503e2131429342218f1a08823c4c7890fb64282690c035074d34460fb8d109a37476c8ff83989a3300c47214d1783de13146884d15a24642943e34d118e5a45cc3e34d0da1ae01ca67ec05319f91a8635085369a1732142934d09844a451a680c75917e933fe322867299fb00d40398cfba162202a67ac175068d33ce409883b0c0933c615685fe983f307c1dc45338e0e1bfc2994609875a1822554c5651551087e306821e99df12f49234ceda3fa469a675cea323e933a60f890b2992f195464b47cb89ea1f2a673c03b077130a638d8c2899cb13dc8ea4ce38aba483a66fc1eb23c5337638f91bc836b12e40da4c238b02308a5cdca7317351ff627c87fc99b700e41094cd3807a084a666c56320ed332e0fe8156998f13f4865485d89fa217242ac51310a92f6e0958bda89c701042714cc58caa47ea661c35323d132f60f591689013081440447c78e5a1f1a1cfc731073d32ce2ae880a9963398412b82651c91325e2a8854f20d200ac1e784ac992b13d48ca4bd58aba01045ea4c938cba4702644c5810b06)))) (q (q (q (ReplayFast.packedGroup 6 0x9fc17091168edb1a5c0b584ff09c11b2e3b686ca9c332a9c18b8a32984709fc1b1829896bb17f45ae863124992dc6076862096bb0de438386ff0dc60f5c3188ea2969311345ac4aaf94ca0c5c5a4494f929e233a330c66106a20d545574661958e0d3c5b845ff9c320bda2c0ca83062e2d72039c6ff0cc241ec2c0870d232e248403990eb184642b22c0c0730b8247642c085fea09b073c0eb80a1023d39860b987b5102a32f26efc5f719791e663cc82c1059a2d0a039c0730536172433085ff010e487267fc629097e14048dd4967895e259a5b5c37905411ece10582968ecb01541114715a34a2032330c71519ba1982331c1170eca4742330c6ff0e2a42bc3d980731672175c710866324de13140f687070bd6489c1bb82970ba6377c9128cf916d60c945b1866109e613dc2778b7c8cc31a6439285130a4620344079201106e19843624b6b8e2a01cc91385c106ee0a5c37f90af1c422ce42eb87b30cc6082c93781ed12421c34693871316d6417c188910119fd2dae37f8715215e01cc59c85d70f6607b471084c50cc649bc6ef92270ba61c942798523101e20dc2858b6b0c521b126efc71506ee01cc14b820b244e1bfc85785d71672248438391e32336308c8d346638dfe42bc166879903da41d440788371022210c40682c5059a131439285130dfe42bc38385eb244e174c67985951bbe1c4c8cd8b232402198c8b64cdd86fa1c1c37f850f1cc11ece38a8073244e17a438a80730dfe42bc2eb8b391c421bfc85792510e0e1ecc8cd904d14162804192835119b9413638386ff215e1ecc8cd84c524a2499c826832506a23442826c6ff215e1c1c91383770f66466c933829704161c3482682dd2202420c82f850b21c613cc0da8a06a09b17044908c2304de33fe11685e70aa91ece0f892510e2649ac69347158dfe14cc67f807312421ecc2eb871519fe2ce4906916324de48fc92b904d16c544d62839134a09b2ce40f6871b165e41343da88151c4228de38d84c5146d48fe16091fb153d458e166879924ae01cc59c872303da483416682c516460d4c8b14715924233fc03987150f671c341bc82a1052e465c90685c10bca0a3400a802324ee49d461147158bae33fc928927316721c5490689cd247e282c4e989f314020c9440b87b3209948fe90689cd24e62ce438a807324ce458c59b89cea09b05a434c83830bd61c346618173059e0a9c841830f21c6044c28b86432099458e710923f0a0a425429185d3101a0a6c3d89162a4cf415c4ff49cd939a273c1a989fe99ff1bfc2998cff167238842eb91a79bbe1c4a67fc6ff0b2a14cc59c8e210bae346c39284c50e260c7c8d38cfe8e271c4c9335279914a24ac160896c939b0d441aa89cca4ef09bc116855524eb0b74934527383de07944e7526f8f320b045a1526d86c60d22934c11105d9498e13c82a8a4a3498c50740738dfe14cc039505186e64142926c5c1243f17942aa407380e61c3493791d984ee09bc02d921e8e271c4c1669268a1830d34730c5e90dcd377e3928e611bbd41462f490c081b303642924d0b8e4a190c25c8d0a966f0b0c4e5484181ee117a389d251169d01ce37f80730a670db41ce407380e6021c13689210b6216042ca870d1c4249b410c8b3912421c3411f924d00ce488493290e3097214cc2f487128a672ce4392884103ea2cdc29992570c861e6428285231022210c314866c90831c9482886431082283c8ec89cea4cb042c8724841a4ca0c6442090f8a4e303e41794e1986c63862299c2cd058207cc58e8b430a662a7a92dc37702160bda35cc81f0d7219b292bcab3248b0b1454c520d8e0e1c341b18cf585b248341a34799970e0b14599453386aa191418c879887af0de429940738e1a248493680730bae2ce41eb8325063e49445ad43d78bae3884262859524ae2cdc1f982411e660f5c7db88338ad620ca1ebc70d07e20f5c136924d09590f2e02a83ca80e72ce4490870d24da38842d885810482496c2eb926b098a24842c085950e0e17ac389807306ee491467a526f924249b68cb80b30172492a933c9f924cb499c4fd4cd5a4ca3354935c325063e27e2932ca0d138a0c5c4fe5251858a2c62839c71f18a11c56393872314151c4e38a87070e261bfc386837905321b8c10585c920e501ce2eb925124ca282c4e789f900e6283a934c2c11639499e16189e8a4cb498c1618e0d13a533d61bb8cf50531498e4fb82c3144933d610591b519ea1552928c9ed13e6272c4f489f724a219141aa8798a4b717042ff50e3966e414687189ee9c4341447104b37966e0b141608b78a4af1c940f88643234e19ca828d051059a496a59bcb2b059a2cda710ce211439438e50282c3142941465bf82c116752ce659c9051170a0b045a05051a0a2438a59ccb391445175e92b85d71376498616189b4a4b70b14596525794d6270c1608a50a47f48fc16682c5165a1314598523f96721314710c9f10586282259cd051141912ee25d8b38966b131425e8b34981f04cc6074a2b945a0c645154a6382d2388252bca630632295a91ed1d5063222e24a7c979062e253a84ac505212948a61b182d905a1489e1bb82a0a44b02749234da7808200f477d4b838e4e0e625b0cab116c20d4c5c14b9981da044253acda7173229d453d4b99898a12f45cc4b9fa4522e7c912923d14eb) (ReplayFast.packedGroup 6 0x2f2c1fa8d810e9a347417d8b4e8e9b0e2c1c6921505d235e42338d988d7b02ac6508243044208641c783891a720e4c566835984da0fdc1374221815635641488d03065608845e58051049a0a5460c86bd06b23282110cd590e9a0a4405582951832328492c803904411d363a680ab043209ba3a6c0ab1b1a093c1c7838925390886110805507cb0f946b642219a0602ac1958243044107be0f781f31381100e1f48c6e87b3080c85541b3836633021d4c0d71a1906ce0d98ab7085a362a0d9c3a91a5a06cc1fb8be887531d346c583a9082a372a1d4c1b317d21d346c583a90abe31f21d4cc39011e06cc5f4874d1b160f646d883a90072080410987810eaa314c3a18055080631f61f88c6e8eab0fc4003474d83662fa461c874d1c2e313c6f1847308ca001c1fc8df88e9b12242388c7d187e378a0d9cc390072096406b81b31b96023c054874d0ea906ce2e78d13036615ac2b28d8b083e384a3a6c51d00a2014c3a64c5381c2037c6294d2d84b631ba629cd2d18a6378a622c71f18893b669698ed908e23b5a969c48908e63e921acc08d04430d642958529044209ea1acc21306b21de4298878b04f545de2af8261194e45dc5d7435986b2084a968c50503d646ea64ac4f5192a462442651a189fa4682967c1c7214d4b3632884a69b6736cc0a35119871e17f438b4d6585d6056a6adc1eb223105fe173908282f705fc0bd4c5b9aca356c2428c5aa2c31b248b08b82a597060435983468a8315042a8863aa353141c8d49134a30f15bc31d417b82f600aa1ccd1870731454e0c09152a593142427446ab8d561abc2aa40278032009c0885209802a48222c1c5830caa1552001c5190a2a000a963c4831bed200e3c18802a58b1f5413945bf80764ae43ef83b8881b30845d883e31861024628c8515012216fc20652c38a3214542898b8ea583007c0884b8d8a32145c2898b8c80071f5c39c87e30f92101c00183b8a573146428a92b8a57f146428a85b9080909ce28c851704e54af612f8cd2a577002462352b9811e101a95bc0ed0055486639c9218a56b014c1e242d58c1a0b521bec50f06f9493e398839c88b7139422f845b0caa46fa8e4c5b9081546362be80510f92493c3c291c88a6b133403c42d39bb2463424f4005848a0bec10780050ef214d41694de983ee37a2959c38d0ca61c5a829d053047d4ac632c84aca35b05a48d681728c2f186c30b8716a55f195438b861b095d4ab62368f469eb711c47ad4ec58906122476252aba0da2ed2954c58704794a9e38d90638d3205cc83186c8a54b18443078716a43f1a5c27d86c49a97041c08791289a93352c6a481e08c9b193c32685548bbf177c90f52a38b6609da857c733215d41e65fa9079081134263298d08a53f169c94f52a18e5246f294fc5ad0d450c0e10d830280f31944256407780f2000403b529da53a2b444f182c115f116362c68716a53b4a7416682c313a94a7656682c513b540fe2358483207d4a6e8fe802b2252016c15b529995f627941668b109eeb090c12b8f74a52f0ecc1d7843aa52b13ec225903aa527184c22c529185ee0bb430a82e286fb0df42f486e8a51f02ec0d7528d86f21ba2945c3c918dd323e647820ea51309649424d0d80a6180c2ac82671a194a1e943872b059a279c4ec89cd23f14a1e57e8b6115ce1c748fc4a8986a22a2252dc321062a296a5b0ca8b15fa0d4c5734ac586a22b12555caab16c1495e1569256a5032c1c58784ff151d2a362818a8c99cf158c67341b589ea06d2926c2852501162e2e4858a9edf15ac7b741a38346493270cc5d31c314956391925486df1cc41b751018cae44026f6c31f1bd945562fc9154a50b159466d50eb8cae43aa286c6a70a1936f632e8dbc9a6b164469a4cc58252331226bc51509ad10fe28c843e8b3b081c2ce4e9796da3a5a56dc31915b54a0e3928522a0eb41d47514b01961a2c0425e8a3e9e17217c767847f08ca3c2a92bc05b24ad4a060be926ca4eb0c8c53e4b59a4ea0c541918b58a4ff09fc936527d969a0c6c534527b9f92099c72e4e1d9c3a290c25c8a3c9c3b131470e527785b2445a91fc4b7160133c691f8af88b17162c6784f8d83e23e3293acb81063a2d32939caf715be0c64586526f83ee07ac5454e85890611ac7424a8d89ea2a32855c055215549ae84e820ea4cf159c7b8504b9dba3bac2388ee09e3b0bdc8ec82ee9c9f157c8254d339e3a393c6994f6f8ac615747b7501f8abe15942b5901ea4af162c11d43d78bca0f5a7e3d257091211cc7e352579f7e11d47da4e37a4ae38d471b84711c75495e92b848908e63a1292bce7f08ea39d2926c047173148fe575834f152148f66cf8b10a4773b0c09d8f32a44b3bec09d8fb6a3c7047c0af48418c3e2102862c08d2189475601e8e34a2b315941094e198ac6058261dc0351966456461d4b498c7215da517ca2f1691298e0f58a629a870c7c83f4a2b9456386268dcd430986478a5a4cd1b247528ae1928a2a889b11345a4832514b5253e8ea894ea41b05ac27c8756a3c712fc53451d5a47a0c948ea51d981d604425e8c0ff17a1469e0f2918aa2db04f476d51638c6a1a1a62ed197025e36f48808c5c96db0ec41d783fa945f346c0f781e9145d2aae5b6835106aa2aaa5b6cb6d069e2b0a1a4c27f02ea0da41a446cb8d3205a4365507586f2)) (q (ReplayFast.packedGroup 6 0x432c18750478d2e331c38d8629100a464280fc629098641fa3d4c1f1146e1ea46f64f7583f242ca7b7c35119fd3c464f08eff859a2bda546ca8d25013b4631b868a88bf185c22f436986d23b4270ecd0f1615356e2818d5a9b2307ac27c8e48985f0d448fc49098a0a07ac8a2424f985e3644127488191022422687c9e1058a2b3a2e1c3b1079a497c68745c18b82170c38b4e179c1a272251aca35058a26ca440c8f9059a22026edcddb05960b244dd4e138bce17842aa4e05944a0b1c5c3464984fe19226f1ca1d058e2dfa5b7c377035d2b166f18a408aef18dc2bb4aada4822b14556835516dd2b161a78ac49bff274c1608a9e9bf702cc14d4df985060a626facf491eb211cc7614de393860b1c5354ddb936628ec1668a409b971c3437f868c9b83407c7b78f4f0ab23d32316c62d0c6615526d8c36d0541366637e85329b273d8c3338f669b1b2ce426185d69b174a646c582cb059228326c5ca23058e2e12580ce1d16012b4e56982c513c92c1625f84b3160935e678184791df9358e6b18f1108fa3c5a6b1c47f0912411a698c2eb0531343e32884aa996f3bfc24090208753152c1d4483d907a343c65b4d2592e20b2c44a4d0f857a0aec5054cb793e60b1c5974c7586da47c2629cbbf05d9115e6988a1c82530ec41e681290956115c2aa424f985e3c641278f36985f096c7ba4bb99e6e199479d4acd81624822551c9db0632275a53ec573177d1d7e150809705311d4e7b38f3f05d63b0a13dc257106502a601d808d01521d4c3ad878b0fa209ec29583b88e17099412b8f628e07049432884cd0955167e0f584f90a49135684b879a887307d4830441f8246359a1f8c4d519650f560fe906e87530a0c432438b828648ba17dc05104a21d7a152d0d70b41091601783a8844708f486a805f0dd5038e26780e2842b12d433941dd85b244920c9c16906a6064a0e9c7332255072e0f584f9217a4624270400d801a279c1668afc801b0b241658a0e800b001469292311bb600346fa81d318ea0ba40e541d3800a34949188ddb001a11bc6fa41cb88da3812006caa30852003a002ccb7001a08540028aa3001e10d421b829e800b00140e58039185d072e0068d63042a343c1988aa3001e02ac0ec870b03ba1c0c0e581d308721b9c6a480bb14f900160e5800d1ac608546878331015607640ee81d3000908560068d631546003c055838b071e33e46e08215007230bc1498dff0aca090c108877d211210dc6fa821f8d8641da10ac38f071633e46e0821f1bfe16e410a421f871e0e2c67c8dc1001a358c551800f01560a4c6178243041e1e043ac821f086a37d210fc08f0b3d08560068d630aca1edc8488df50f021df43ac9089042a209c70242158aca2a8c0078437185e023c566821f18e9003665b80ab0396074c0ec81dd042a352412282fb05d638142b48aa3001e01241bb82110ef21e143cb83d5001a03941118ddb0afa2e646fd83f102bd085665b8c75007a2a8c00780ab042a0a446878243054a083c3bc878b1012107c6e04215977232dc63a803d1bfe085414d4bb9996e31d401e8aa3001e02ac1478d0f052a37fc12182a522b21de43c5880908423702551cab7196d00160028d4895070c9462946bd8ef22ee210fc08f0b72085c89d87790f021f4c3ac840b015a134c1a99207043e376a10ac0df051e30bc1c7838b19f2370405581d903ba072c0e98cb71a92091417d86bd042929f617d8aa2921f29fc6bc890e94cb14748be490f921e29b44e282cd14fd28ce05d9226921f2a0c53e871f230a2994487880d101e1ec43b488371b0228cc282835302d205cc8fc860704f2174c051836d0539243e53e890f146636061b890d0921f32f454143d787ae41d2324c363052d191e3d885050d3205a40b98353240247e44878cdf0c8e19243c94d79938a0b341b78a6c866f05a419b4c7f86c631fa6b9c0a308c135b65ad8a7e9ad7011495b4d59870a04543b94d39858e0b2450e46278c4e17543624d2d839e0d1a3f9c523091e1fcc4074d1d8e660e72689c25104aa19ca686c6ad22b9340e1ae839a8dcb188c3724d019f8e412a660c44b23c10b5607282d4994316a42d7855498fb1c141a34c53863e18a45a94c399082481c1774c198ad6157c7dd4be98aba499a5e5cfb71f8611cc7714755864635aa227ca7f06422e12213c5430a7616d21f2c5470a7e16d2195cc931a6a36f2110c653061d08760b881a681c7021c0ae400f987208846c98ca10aca0f9414c8427043a038c68e8d030b760cac0558d3905f608443bc82eb0f161e5c6cc827b001e0f52213c3e50442113a1f2cca1084e30643aa80d7179630e45f4838f071633e46b982211b2616e4055928506fe1de430187851b1a30341f247558eaa30e6055824319412fa6055838d07122fa415d82bf04362d3a5f4c38f071633e46b982211b26109c60c85b90eaa0b141bf8ca0959b00dc0c280ac86ff15941bf92848eab109c60c838f071633e46b982211b26328494280390e9b34043c046bd8b724a1401c8aa90f020b14680442781563284121828f1ab208846c9856504221df4844838f071633e46b985b9084d08861c5838f0d7a0cac2e2828d00460a4c60c8221069a0e3494880ab1942090c01c820f0f021d641c5838f065633e46b9808f0152088469c839301560e341c480d7058a) (ReplayFast.packedGroup 6 0x79c3b98113023a153c29f854d0a8e0ec41da8c7511863664257497b918e454c45d497586de03f24b6c3b1076a045408b8965929214b44c64873914a22a44398967115521ce39484f31b0221fc0f5889b0a4a20542f7851907620ed48c28891070621cc41186450c8622fe446852d113921ce1d983b50d221a6434f88af11421cc41b9909909e120e6392878d0a3e21ec25c912b11390d2607e834910721ccc45483a314ee078c0e281fb073a21ec45291b710fe0d3439488a102d613e407f8e489073226c45485ef0a320ebc1d988ab0e4625942ca83e50d0622344b68873070a191440f880d1072229445f878d0c0a21ec2e9912b23e241ec0ae843b113a3a3c39881a1097246dc45782ff0a3d259645588a9113625942cd88850d0622344ba8873914a12c445587230a3222341c285ef0c8a25b440f880d10e6147a4bacb6d117e22924b6c3b3076a1a4427488a10d2e25a61b788ae917f01ac04388be90e721cc4524965914a153c29f83af076a21cc81c901908e241241b7863a917f473c43d48738a0613d4323c87f20ea22821a4c0fd1b020d2224bc497134a1ca44d444978e461c944d1434981fa125c051918512ca0d24439864706de22fa3c8c791134d22fe48a82cb1359191e17f864690e721cc14788be8c8f079c32381930ffb23d4165895e8c8f1da44078cbd0c0f241416589a286931a0c0f39185014625a41a48955127a0314303836f12c5181e2898cbd101e20643b48607069a47c443988bb12b205ac6ac460799be1ff432343498692181c27c836f06da21cc4cf460782d24614014854f0d060b8c303834d12da218c07c82ec8c0f05a40f386070ed2203c292896d8e3214ca1a4c169074a0d241a98cbd1cc244b410285f692d31a0c0f391850146260c4ad89490a3203141c1816906de269c1a481930ece1d1c08a8c7511912596470868311ba23a44b288ef91de259e399853292cb44344b0cc751161254e46e852d11c9226616588d2892f125c44c88e191a60b2c476489986de4a5c2e98497113224548c288f5121a0d4c34c8c83120922661b79185113122fe1d983b5236e13a40e887070dd522661658879874a26b443c895f22d6268a439c3b3076a46dc27481c50f4f1bec1d0479189f2267a3a1c3b3076a3002323c95902c646da24bc4970c8e46141d289a310f223b44af8ddf1359191e2f49296892f1a0c1d783b3092e461421d85e9131223c44b189510a3203140f3816907060db48f888d1134e35643948ce91032265c950878d096242dc4d74497875e0ecc1da843b0692125c8db84e9038a074437d870707420a4437544978d0600a42a7918505c61c742998c7506da1bfc399829705da0bbc1cd827901f2188c0f181c9056e086424b88e911c6237c46e88b111de239c28980c50bde0e0c34f816f1a45125e24b8e6112c222ec3d3893c892f26644ad835321350d261d983b50a661bec27482ff85fe13fc282899885ff23a427b88e68397141c28088e881fb226417f85eb0dfe1c1c86b80fd069223844b683b5076613a44b4816b03ce25d44b280c50e5213e42928c51101e1da424b80a301b2014c0e58607218225ea0e5c9750e5213e40f38965018a03640b58525101e1da40c78031101a1fa489f840110e60a8c1d286970396064c4a980e104fe1d0c3c0879123ee20247914497875e0ecc821843a86930ed41d982ff0e0e03f4274896912ea22644b285eb0e1a03141d780bb0692337421d895312f6174c1c1869f02de1c744b681f50a320ec41da91e709ee41cc672880d069a201440f905f09c2125c4b340fd85fe25d444c87070e1a2594062851907620ed4279896d03ea44844068819100a03f4470850b069225a44a9838302de213445f877281fb259417f89751132031427990d712da448440687e9227e203c3b481f50bd61ca46288873074a191c4bd85090bd225a4200816b16d6028c06c918b031e014c01880fd0e931cdc3a4807491fb09fc14e46478306226486b88fd0d6e191a8bec1250951457626490b78ca2446a684c2791cc125e616c82ee92831a4427842ff9132435c4b682ff11c225d447e90430c8e2dac1d983b5014610c44a08c0112d1250639481f512ca17bc062851907620ed40b584f90b3e44b4628880d102a0d348c090d312a60e0c34f88230e8e072c24b88bf8226259a323c96d11c2410c0fa897b0a0a32f440787690c8e028c0c98c2312a5191e4b2897512da23844bd8cbd101a203c41b87690bde07d48218729075e0ecc21d915d0a22259428c82a3074a0ecc1da915312a61a640b48647226a33fc4a088bf1a1225e2821c1f512ea0ecc1da85d30bd210bc219897b0a0a457485b8ce50d22410a8aec34d06a6254c89dc27f052d0bfe0fa897511fa259406283af076602ec17f84f320ea10ec4b485e909ee25ea17fc0bb0e5225942f78525101a489c3d880bb12ca14642e985e9085e25ec83a89690d2e33941a69059229a0adc3758953044a09e41c1816f24020cfc4a082ff0e8d44ae1d883b5024a132c25450d792ea0b2c44c50cb86a647e285ec3b3076a1a9c96450b38a1641d2821c4e912d106ae0e781c703550aee82182c705762222821c885058223ca819d033202211c482150ab875e0ed4819901108e63c3283fc0bb087541d60bb91b6a0c307e408581aa84430b64110504b8ca6))) (q (q (ReplayFast.packedGroup 6 0x3f434188b714ee24da2cfc7290bde167a1b4c4b112d20da22cfc59f1045233e25f88ce86d30da44c6443f859a0b1466f436986d20b3c27984b10a9e14fc2a68547098212fc4618995224a251447988e512ea10fc5b6808712020c546f44b6d96da16cc4c982c9120125d61a681d30d060d544cb863505dd23ce25f89950a9a151c29f854f0982230c1bb8d2286d323cc4ba8cc717de239428789970a9e14fc2a685471b3233cc857868306a2255c6968369118533ce67989949b33143c4cb854f0a7e0ebc1da8d99132a18ec3148dd59fce11947ee4d998a9e14fc2a685471a5a230c691c1d31a461a0a696c4c11319348e4c982cd11392fbe66388f31ac236646968d2317dd36662598d918a1e23a2691cd231aff12cc25a89a49ac312cc25b88c89a5b12cc4d34d2383a61a0c1a884b319f723a44ad836983f2042c1b44cc7998e12d4663897519e712fc4c6459f902a167a66fc0fd12492fbe1d783b517de337c7ea8f9b1dda119c1748fdc99bf0ed46794cc792ea23cc1da8cc719be124c679cbef08ca11f47ce8ef105d23f9a66fc4b3096e269446481d30d060d3c1aa895b19be269a663c4f30a9e14fc2a68547132a263426088c303a61a0c663834f06aa255c4cb8cdf8d521cbc31a9130998f15342a3853f0a9e130446181d30d061cb45f78cc7131605ac6c84cc783d60ecc1da915312ae45cc85e899697df0ebc1da846908fe3f52249c3af07620ed47ea84931fa526be2f8898692eb12c44b4c921216e25a446784bf119125a625890b7098613044d249618d2e1c84364492187620ed48be48f3876a23cc232847f12420bac1738ed6924323cc23e8465075e0ed43c882e51f4923ce1d783b511e61e4417283af076a3e7c2338fa091e70ebc1da82eb05ce3b542348f9e91df0ebc1da88ef215611bc242900691df0ebc1da88c19df63c1c2358f0c9097444c3c4884a906b15ac41a47898ca60c32228c5170a2a11423aec2010072023c8b7475b8fa62fba2a9d00708de3bea21fca770d050e5e38f91f485ff0ed47e142bb85fe0aec74f83af076a10c416bd0f11ec10aee17f83b5075e37d407c83b305fe3d5c04782bb00760ec47a983b51eb20e941d790f108e23d847b3875305d23c9c103860d01ca0e5c1dc87c90fa21e5c39b875b05ae0b5402a80ad05f23c6c1a780fd20b50e5e2b1842f1ec90bfe55b82bb875e3d2432382ff057631d487b42bb876a0ebc80383b320060ec47fe8d7f0d061d7412b8393072a0e5c7eb82bb06f20ddc1b182a3122a234c47a88ff0d3205a421f878912023de429685528ebb0ebc7db42bb85761a0a17fc3af1f6e09041d78f490766400c17f868312420e4c1518fd70eba3ac401c820f0ef21e043c5875910120dfc7c7829120291d761d7868307263f5c1518647010e09041d98295051e40547c7879d233a15943ae922b129e16cc80942ff875e0ecc1da853306de0db437d839b21a2071427882ff202210c421782a086ff00e42dc837f059a2fd243cc2d9061a0c2c3828d2c9017158c405464790f2191c46080fd11520afc44448c18c8e21e416488a890f3191c16382cb057a03f4499464787620ebc1fd88c10b6616541da84970c8e268c45489a9237a07d4408880f10861da443c90f9129a14b44c986431a1619b419288cd20ba413c74788ed01f2140c88f862912be37c44d6487987620ebc1fd88a90b66125c4d191bd1022210c4d485950d060db48f888cd1b9a25341b790d1073a23b437e86fb19ea21e2323c6471181216e67d80748c8f0ec41d783fb0b66125c2ca885b1242191c470c8a5058a24aa323c5130c8e0b1495081f5126e248c408880d0bde210c67988e10c7a190c88d892491c319b41b7893b0d721afc1b68d608c8f144c44d88ab111217bc1c388e111de37543c6864710f60e7c45748ef9022203440988431076181435c896891c318f4321911b1139216e07e82cd115622940fb8dd91022210c87c885b11192306442890d058a23cc44cc2cd01f91d9638286fb0d1115fe2bf876490e73c4c239903690b7089413647fd92a214b44cb464789e6141427b86468f3f0e141c389188f2312c478547158216069a341c0fd1241181e28281eb0e3e12cc66391890a450bfe17f879111e10d2631e879e81fb03f41a486070d0621cc38a8d8111da2264474910d11dd1c566c089608d0703f430386831b022372341c0fd0d06181c1a4887311c2360407e460781fa0d2443984f312ea1c5442d918507620ed4303898912c625444d380c5070605a42968997135a1ca467446078ffa0db446089490d06181a460c3530d32079c4848cbd1cc2174c40782790ed20a74459c0a303251ff68c2893d0d061ff242dc715230a21cc0f384f307660ed41c2811506da230442d895512b614640628cbd101a1d1c0b1816b12b213c437d853290b704541c281e709e605a41a9885b13061c7c26088b301a638f242dc35302d204541c281e70a3203146ac87470386216c3b387b5032605cc0518279053a174c8fc871d0e3e268a460c1e71312258c4d38519018a05a46ac8819224226b238ac8730e2a031463a88c08e2b337c8c2887303ce13cc4d78c7511a222e445d869906a605a41b6839d1192233437e8715224126be66f9185135e05a463a88ba99bf144c28c8982935f26bc40c8c7511a232f446449af870a) (ReplayFast.packedGroup 6 0x942a686290a020f5410d80fd05c60a347d38f9506621b24178885881f70c7c07d40c389e6142c0da821b1156065438d838306d20ec41da83350a260f5407e848f0c7a191447284af123205bc0898125131607c4291880d0e8e25340618838891f13cc24785130e361a6437c448f87aa03f41f2c9a9135e248a1eac69903ee3dba19ac195115606d410d8699070626644a485150667268c4b2871b06d225a44108843225644bc18f88c885e3205428f421b87620ed429681b58a9e14fc1be863b24b60da426882ba832b0df44d3837d00e223c40ca88ab0ffa0e0c289872505e2267c27a81b5132e086c406881f131217bc4d642f186fa01c485988f0843721540f8912b11a106561d983b50d221a7c5ee899e80e3153c29f837d0c760cbc455836900520084012854d075e151c1d983b502d201c40ca89a70e4a07ac291880d101e20643b487c507ca1a4434f899f09e2073c39d80fd0d060a3449d82f105c6254411f83330322475c07c88d119963b3410d848e86670ebc1da833506663e147c484711f0d0bc6038837d0e761a0c45589a703d60da439281950a46203440c87c507ca1a441d983b50d3e267c27881c505e20d341cd42f18e761a0c038837d115606544d381eb06d21c94291880f0ed205a42a7853f0c760cbc0c891d701f223441ea808705e11cee455837d00e2269c0f583690e4a0654291880d10321f141f2869107660ed434f899f09e2203c3b4834f1eee1f1c88f88d1064603e45a8848f810e24521f2c7b10e4a144c3fe81690706207c1f2893b01fa0d3c3e38319067a0c8c4a88279233a24521f2c5f91311065628189a680e3060c0e5835311561c6c34c854f0a7e0df431d86290d9221443d88cc3059e01c401481830036044417940718a9e14fc1be863b115601c41a986290e361a6436488510f62330c16782f280e3153c29f837d0c7605a434c88ab0e360d4c31492a70d9221443d88cc310b21dac42b87f506d203e4180848f091a065488f81e701ca03f41b4807102aa0aea038c03b011a04cc10283a507620f948628e4b1eaa014c39d807087cb090489383e51a650df685e837c892f190c403884c887f0ebc1d985e920fd0df6455836907620ed424b843f134626740da84f5132614b44a687430a3e2044421837d01fa24cc2fc898686fb19141b483191a2a19bc1a7862306fa23b23a1c3b1076a06d44c9852d129a191434f851309ea1be61c18369103e203428f443f892e10fc4cc897f0a260e0c1b483b1076a1be447381eb02d2296440788190ed22dbc07e8683124e0e7c06488c719d235643a14b6f8a062db623088bf81461eee2f48b6a8df3124c16688a0887f125c1c188ab07620ed428a869f02de10fc4b2896910461eec37c89490a5a263422591a111d222941ba82cd0d051be628a849712d222ac4b288230ff61be41b48899131a22944ba912b119207b46ac489988963a2221fc497087e20e634f8515070622ac0da84f5117e191444c881f101a20e244cc5ef113510fe0b7869f070607d43e588ab0a2a10fc1b492a1103220340fa83b1076a22645b6881f0c7a12bc0898773018a24925b6c5ef124922661b492a1101a191440f85ef0be2226449149a98bde17e449948e587620ed432186450e8522ae4d488e501fa0b3445549a5932610fc44e491d87060e1c48e48e390221e94406887f134a2db43a380c511c52db60b1816f11be30946f882cf1bda23724d2c381070e03f446d47fd87620ed432187fc932b0ecc1da881f24021a5c5f7498b8a9e14fc2a6854707620ed43218645118614b445c497d86c60b64176497b87660ed440f92010d2e24748a9892685e3153c01480fd0d06449c0fe836d07420bc437e914705c525961d883b50c8619144b24975818a260a4a9c3b3076a25ea3fbc3530fed24de06180c5124524961d883b5128614b44be48bf87620ed445f49218e4a0da41d883b50cde104c3fec6450ff9239649b89a9058a22aa470c3b1076a24642968924919f032444d48b187620ed4321864512a5213e162899c8ecb02ec5b74743931614b44a3449586d24b448dd81f111610da624a84b106d2248485b88ce892b12c41b48921216e232426189a489270dd4341436986d225d46918743134e072c4d1896909261c740e28495236e26623a1c97506d233cc69188e911ca0ebc1da87431332112c27e900908fa18d481d449389620da45b68cf312ea25a469188e911ca0ecc1da81cb11c21c7424a8999236e13a40e787651aca124c2328fe4892b25d41b488f31a4623a447283b1076a112c4278495204925d625988e5931a348c4728b6d06d20ebc1da89950a0634b46bf900908fa40ec17582e912ea3f926bfcd2311ca140c696899516da0da41d7846508ce407417582e912ea3f62696c369075e0ed46bf4d2396da0da41d783b520ea348c4c5898d09ea34b46bfcf091dfa358623490089a5b042c5b64d2382160da483a83af076a12cc784899908963be423d900899e735fc6794b6d96da35844c64cdf88c63be2663c72d0e42269a1b4c43106d1233e26088ce932b12fc4ca4b6d8a9e14fc2a685471ac2130446148e1869a0d540e9868286d323841b448f387020e1c07e892a86d30da425989a291c323cc5b688e097df26648a9895a96db23cc44c88a492d317bc4c148f389660da245bc2cd058a)) (q (ReplayFast.packedGroup 6 0x25fc2f7913f0782207c2de82150cda12342cd80f91206021c5a88df0842b189431586a0836b22ac392836910221fe4321849d0372203440280c90d6e0ed426f84e10b7a1a6c0da8205042a199c12983f307ea40e4741842f006a0e9c81e425386d20ed432383f720690856455862b06d220443fc8643093a046c08e8119093612444218025074a08542bd859d05fe13441fa80c9076a0e7c72d8f990d06218416c82cd1299086e01a885a840b22ac1b487f90c86126c1da83af06d2401c80483f307ea10bc218900b1cea40341228eae836b0da445586431022210c39287f9093619b42bd880d100a12740dc84e10d361bd426f85bd023a06f43ca87f501920e94246848b007e15741dc87c91036080c102886f10d20aa443680fd131e0b1c112886a82db03fc6d940c98192269c0b688ab0c521c6c064821b0a32153c29f863b004a0ec41d983b512b623cc4b29153133213ec90f825310a2265421e81b5085e40c20b6c0c9004a0ecc1da816d09f62fba194c3b3076a22848a9889082db05b445586290e36032410d8519004a0da41d983b512b623cc4b2915313321a5c364885710a2210c4ca912f0bf224ac07e8319064a0c8c4a488c9120a0b64112911282db22ac064821b0a321aec198816d11e62524194833309a10ca6064802506521a0c1aa88e9017633ea194c0c9076a0ecc012895b22a62664455896511e61c6c10d851906d20e4407e892b0bf2208c3fd8899040f44ac4c6416d87620ed4296834d115618a4064854f0a7e18ec01283b312b62634268915313324a54288817503f210c438a40c982da0ca406480fd06d222ac2478501032a203c41b881110860cd4392912f040e0e4c3664253a05210bc8154207891e22ac06480fd06d214040ca8811108644bc1918725066a19b40b6854f0a7e18ec1d88603040e15ec2be8f7d044a2432103c8ab0e4a0da42478501032a204442183350cda032407e82070c0615648978323004a35543498695074a0ecc1da84011036454c43842079156032407e8369091e14040ca8811108644bc1918725066a19b41c0880f106e203410d85190d8a207c2ac85ef0be617d463140c991561c941b4848f0a0206544088843066a153c29f863b02da094c194866d0b2a0324191832507020e4440a821b004a0ecc1da83e507fe454c16c82070a220d9417742078a320ebc1d883b3076a4074814903b205e3e9c2ae857b087a081c30485bd10450ffe85688ba87cb449c47a82d91095094e0b683691156123c28081951022210c12940c982da0da4455848f0a02065440888430192094e194912e81931a0c0b683691156123c28081951022210c19a87250a9e14fc31d8025065219b4064912707ca09a41298e5107ea3e0a1f2c8f506ba21e2064c16d06520904064432987620ed42968025115618f4321895706620b648a784d081930ec41da816d0a5a0be41b483350a9e14fc31d83af01920ca409984d1202e20cc7b340c991561c941b4848f0a0206544088843066a19b410d83e502da0be440687e90f2a205428c854f0a7e18ec1d983b50f561eb43c287d307fe454c24a897b104603248bd91550d2e2ef42bf82a8892b0ed41c38def124e112c4704401874a1a5c34a869310ea206a1ffc02511560e94438891d12be208c2cc85970d2a1a4c40e416d86d222ac2478501032a2044421802502da24f432280fb225e22ec18c8c750d0505b61b488ab091e14040ca881110862054392821b0a3200940b683850c8a03ec897831901fa1a0c4d488230d2e0df44a9416d876a0ecc8a983691156123c2808195101e20dc19a8725128e1a5c90f86c90ba60d340b680fd06aa23741ecc0bb11f905b62a7853f0c760cd44558725091e0da42808195101e20dc90f8697101a1fa440887f5102a206410d851900420e942a383b1076a1e7c11f89190bf203248bd9155104610041ff863d0c8618fc3208945225612bc45c811303e21dcc26d816d091612347bf8563007e0f62247c33511560da41da83b3004a258c8a9899f09ea0654408884312421fe43fe854f0a7e18ec1d8848f12a214b44cb844b207640dc24e851107ea13440899264891f0c7c18c88d10d060df61ae91f0866b0da44558629076a0ecc012896322a6267c27a8195101a1fa440887f910321ff4312862b0e4a086c28c83a5076222bc4d681f5018a2f0c2f7913f07fe0cd44a8852d05b2265c22583c123c212744688119229e16743828fa32336144219ac369070a226440f899709ba44ac6ac88d0843722ac10d862913110cc61b482ba84370094455836907660ed44c4895513061c6c8a985130a0206544bf8811101a203c40a86970ff2210c4028837243e086c492864305e3112c24e81b92185086e38d8369070a191433688230c02261a0e5c471204903ee32280fa836b0ebc1d983b5200a40b4238902e832b1c9428f416f8c8a0c6433740c387620ed44ab852d127901c661790b52245009606180711156065447483d501fa0094197854d051a1a0c314854f0a7e0df431d8029075e006c1da816f1f263e442398ed318ea04420b7c0711156065447483d50d0618a40e586990a9e14fc1be863b065e0da401483af00360ec41da82bb18ea044426884950a5a0cc41718ed91f41030e0619075066a030c45581950e361a642a7853f06fa18ec19783690052) (q (ReplayFast.packedGroup 6 0xcc449c835311ae42bc2a0433186ea0e7c01343298c4608341b682ee86070834105835d068607143d3834485ff08341058367222d0aee38286fd06ba42641a342a980360f5a129c37705ed092632281150ec61e9442181471bda19bc07c91de8443161c13590ec842b19e433f8716840f15f42af82490b41081638686ff0d0906d6327859283573b3c42f879110e505b623e8467201105ae23c847708c6403a08bc4fd0a0e140c5d1402983d607a40f38a08804b20f494e40219bb62b1200dc029004a0da40b5868300420b3439582bb0036133c0b6887b113a0b2408b8885210e4a8a012c8a502d61a0c16680218042006c2d9802506d20904014801b0cbe0ebc1d88f331f6e3f046718fc881fb45340e88852804b006c26789a3119a00944b38682804b00944a680210052006c1b4872d1bfa01ac9514021915200840128547047a243407e90f70036133c1fb83690ce903f60da801b06d2191c267816d121a06ac014899313462334325811d058e474c07e876112661e8c18141b5804a25320d5c01b06d201ac32384cf121a233403788a8804b06ac4868025058e22a20d5c1ab119a0ec41da852d1326045c012802906d206d403589a30e5a457a012c01b0d061ccc07e8025224e4b3c08c4025804a16cc00d402584ee006c34187330662194c1fc868720960b9c01241ab80360da40d541bf8c9622620dad2a3003500a600d8369005206ae26782ba805300a400d865f10f622dc466418d82d246a20b6d15d0035046e39791628053046c014816b0d060c840b5868300360da415d84c9254623d448089051eee325446990b3120505ae4b3801a82370da41fa82ba82271eb43bd402980520c5c089894d059a2232089c16d113600a4190816b02da22141da83b322a6228400d82d90f12089410c8221039e044c329920f07020cbc1b488af1112229427b85f90236448c43f880d06ca1e54931834282db006c329816b00520c840b6822105b2483c08981cf0f12089448a89050e420ed41d9915312060e041b491f511a60d94429416d82d600a418b816d058223820b6c01b05b208840898653241e0e041da83b322a60da4663816d237a20443fa82c1124e24ec8fa84f711b60d944be82ef01f2188c225848c82db0e4493c416b80520c8418b801b02d605b4062894311fe089416c878882db00a418b888d00520c840b5801b05b21e24112888482d724dc467888882370da4457839706510466329831081931d1c3b3818c81871c7c29140298d060d74012cd1d003722ac08c802500360c940da401b876a0ecc0129153037e04640b681f111561c94289813301920da401483af00360ec406181111162239c08d88551022210c3378ecf09a214b446e811511c5030e0b580c8804b06fc08c816d03e222ac3928133019200941b483b1076a237c10290bd0a1e256427a885510221d8c4218207028e03e447784d106f612440d580c3095e191437e87050dca19ba103c119019222ac1928492837f22ac0b68725023203240128369037e296485e881112b21fe410290d9063e330406142058232009408a8117018506fe06486a9076a22ac0b68725023204cc1b483b1036a0c948ed90d902260aec268834d095e1bf4455816d0e4a046409980c906d20ec41da8a591022210c86c814b022601ac32384d1095e18f43378623226106d606482ff0d0505b608c80c9004a22ac1b4895b11e625b485e8999114a07b44ba81bf0d061cc41b081b502da0c7c1d08949038a37c20dac1b5019106fe4528975023207b406490bd133225b445588f306d20c940b681b591d2364421f416d8a2a05b208cc0c9023205ae287843e8233032485e81190237046c27a850311cd046e47484fd1331046606490bd11560da408c81b511e6259446488a511d226644ba820702d6079c28a811b1292226408e876e82370324012895b02361a0c45281bf058e24120dfc0c9004a256c4c7811b044a49e20dac3690e4a215452c81f510fd046e0fe8214823306d408c811b1022210c06490bd004a22ac1b4844b13320ca44a98725040a188c1cf8683058e240c04381bf128e43e42ca8276840b22ac06490bd1332204442182050825085639883610741081645580c9217a00944a9839f0d060b1c18c8903128e263c112884f124d06d608c811b1022210c0da88ab040e1c9406483690a9e00a429f854d0a8e006c1d883b5055106d689589a48237032485e802512b222ec225912b12ad04664078769101a201440887f9019242f435b802511560da41d283b5036a21c44ad88df12b2224445d872503d605ac8d0912b09be1bcc34d869d12ae126c24e81190236085431582050912063c05383a70eba17a47ae421590861fd44558369074a094a0dac8111086032445583690a9e00a429f854d0a8e006c1d883b5036a081c39282150553230c4c581110a5a0aa4337894f05ff0d8492742a98c4603241b382f6842b06d4064912b113a0e7c34182cd1325081e10388c8836b2034402881110861fd43fc80c9217a22ac1b483a50c86126c24e811d036a21dc4748999129221748d085bd0dda1a6c10a82538cda1234245857b0aba00fc3ba42158192188c0dfc36712f106d64558725036a00944a980c9217a0da440887f91156190c24e811d128e21d40df81bd0936145c40687e910861fd435b83a5133a) (ReplayFast.packedGroup 6 0x3522018c0f918de00c43d7405183be076c0e681d50dda34f4028874b0ef6329c63783ed1a92100c2348d4688071c0428e870f189e1a82028c03300a232ac917826108051bb62398d47189e12246ab43c999362f1c01981df03b614740e681d518b20f246a4873109a204cc3958d3d0e76355c0ac83e11a821bb412c922e8ddb00cc3a8874b0fa21dec85d88351aa60904376415998de4a2c0ac8ca68e571a740d983ed0e551cee61f84711a8d1cce1f98c6e8e63316461f8d470cbe1cc434083ed1aae11c469e4731806631bc1f7826119c10f2661f8d47048e119469e43ab97f22f7c2388bce84ab1a740d98429179d00c61e48c4f006211cc5ef40318aba00fc0e681db02ae0fbc2ca851d07560954018873109a2197c867882b0e9e01d409d84731a8d1cc62398ddc854b1bac01242478d3a10a40d94159a13a0142018cc6f09620eac1f781db0a3a07345ff8159006229cc15240518066014412380748e57001c21b8c148e2b27044de84b913891c2688a8b0516191be63cb82d48ddb15b4123910919b11b966bb85cf1a0d1b363c188348d9716ac24846bb98de1aec94546c7827a04fc5e346bb8432327412a8bba8d3b1aec34e84f30e121c0436386e70d9611bc23186cd0dca0fb41758c788dcb1aec365846f0e121a7438084f30d8e1b9c1758bfe8d9b1b2c235846f0e121a7438084f30d8e1b9c35d82eb18c11b2e384869d0e0213cc36386e70d76313c3658d7d090a1b32128cc6f2516094465946e1800e30b2365c6bb189e1a7436587090e0213cc36386e70d9b0bac63946cb8efe1aea363c5e90d391aee380870909e61a7435d86e08d3b1a7428d81170d8e13d427d8ac28d8f146c08b8abf0a022af235dc6cb0d7630fc363848718cd1b1e64684850d8d1b2e236846b0d8f10ac6ce46bb9be6120c2158d7c809f013c3a446ab83b6073434090ef07f2055a351c07d00551a863448b9a8d3b0ddc27981cd03aa02ec0d6469b8a02286a341c0f9000d0eae02880530755192e25f8a58893f192c3df8303093e18343c38c0c8cdf135c2de43038c963a2215dc2bb19ea0c3c37d83028c9f18dc31784908c9b12fc2608a528c8f191c25f84c11485191e51f84c3161918f626184c1172518b6085815c8c573c347848efc86d30ca41b6836880cb01945f946258b5a169c248418183021acc1b19198834f07e45a881a68c1307d467f436786ce177c14387410921180606b80330e9a4a222fac5490b0e1614034802a8b4b1a5c27b881f101a030a100c201191d168e2c382090ade19f442392a50b9a12422c6c5a50a52168a018c031109116262c4858c8be7021c951401b803618b22f5c01b1c25177e00d85de8b7b006c8dc459d80362d721d4c01b0751160e00d8d6a8aff006c650455580361aaa2a7c01b0b0505ee00d817a843b006c10e454d80364a6a0b8c01b02e1151e00d929e8a83006c326453f8036352a29ac01b22ad148e00d91e28a43006c826451f80363172287c01b2495138600d8cec89bf006c67544dd80364772081c01b0205136e00d90a289af006c75140578036015a24ec01b10c9126e00d86a2892b006c833411f8036047a249c01b20d100ae00d802a8923006c2aa448f855a0a6a225c20d04121e2206fc0df0c161672038c72100e10ebe0f583ae874b13041d2443f8e4a436a198c355066105b623c816c887b0dac869425184a24632209c06b1189100635390a087ff15ac5f443e58abe4af20f7c1f703dd0f5e1b392768783006c15182fd22510ed68f58b5682930c6c0a443b386a61b2a1d8c1eb1c9103660fa80d8875f1c7c84a43a583ca14821cbc39114550dee0f2913486eb079451b4371898a1e3418f824910210da61b8836905f90dc617e8895058a25c21b4c2c30582229a194c20b06510d862628f8c86671bf4181c1c707410bf617e830306660dc44b5433385fa228c16689a085fb0bf419983611a4a23e219ac1250a690cce17e839111020b1c16488a685fb0da419a82cd05f90ca614c84330f650bf6106830323fa1c1c1058209056207441a5870d238e02f41b4839111160ccc106820b0696223c0fb8329115a0bf443e8375017648da1bac5d3085e106467284ef113d0ca6105837906510da618191fd0e1a471c1b08375127d0d861b88302866b0c0c104820b114e47f415886ff03920cd48538970866b0c0c1b091fd130a0da41a8834f1356337447542fd8d3207dc1c2851302d232f4282880d1bd21ec43a382fd06750cce1a6833306690dd6104826d186a021c03588bd239e16cc4bb4371a3fa082c10482b103921bfc8534369818a07d4104820b23fa0ac438685eb0e0e07440eb91c712960da418b826d010e232a1b4c72d07021f1c6f48d110f8613cc25887ed088e11141df83fd095a13bc4c8899b0c96047426b4361841a082410591fd05621c1c8ff895c866b2254447834f10f90cce05d87b286070c0c48f892f059a221a198c4ff12c10c0e181893906e6082c194c5e905310c0e198833511ae0dc4497871d06520c0c48d869906d21b1c42b8c75116a221c0f683610666245c85789350492131449443698416174c05d829e866b0db419a43618666245c63a88b5063e259c49a43358606246c34c833104160a6444385d31252320c4974333841a0824186830b0dfa4b3a198c34d0606246c10682ef05da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229e7db88331e65206e40d81d4875f0d4c1d7424d848638fc1268f188487090c12c82571c9922961218c989147397412c8f329143041c087802a913f390455b8e64913b227444f8f4304ba39b244fc25f04d2390244ecfaf1e52098472a45d18e0a174244dc10d020a00aa0f0c0ab03c122660e780a10929225622e81aa912315cc31d431b95fa0c6c5a9488f9cbe3f3c1308f34911b28fc57b831715bd222e16c914e9113140c2808a948cb30bec31d43ad875a4ac424845938cb2164a443ca93150e0c64545488589ea2afa440cc93173521fe29c85450c7521a6434852285ab441416a487d823e00ac0ed815a90f749d453448779ec609a4722487595ca2bf418c8b148c3b187417747ed8f4e453a3e3c7ed0f8d21ce1ee84ac90e30fcc0ae486f84aa09b2094cc9702523312436ca4f166a2cf2435cae90d322c3a434c04702b92196391867290c31c9438d8ba690bf159c2b58e191ee509562c3825490bb0ab413646898e1a1bfc344485b8cba143a42bc6ad0d6215fa2c2c5852561076638881d9095917462e8854e86971ab41a54795803a1e52427c1e104a9212e6f5845890931e9c0ea46878c9e1a1a423c38f05661bac02f882a9073017c11e42058c9e081241ac9b3062e275a416c31715c920ae0f0823c9043440411e481d890a12247b6481b94ca1964248474d8e9a2e222c9c3cd0b25015602a84c1096e2dda40cc1f50c121bcc614478f969a1e3c5c0469b89ea1a6a403c1f113751ff628091448ff71ac4248407781ae01da3f6ce911c4a04fc71644538aaa114a3e3ce911c4d1f163e28485090e3efa3e2cfb909123f423d9c4831dc91ebe563850115811eb623f848108f640723d5cee51fa211d47e247a78cb6195c2484715981e1c523d1c5550f3f05ec27745cb8b9607523cbcd6320290ed653d83b517491e5601181308f233d2476184851ec11c3e06b8e9e84cf099c387478f863e29a23c3c1c903ae18640ab474b8652126c39b47498e96050c3a447858136033a3b0c7610f0a3fdc3348fea8f0b199c3358fee8eff2c7c18b8a528eeb199c7ee47739e123fa42428ef28edf0e6c1ce81c922e91d867d88faf0cca3eaa3aec73702371c1408d474d96a60c7c537474b9c6604fc734474982763bca3a1ce5522da3eaa39dc2190156081c183840309211cde31a87338e5e1b8a398c7050df61a1a395cafb09722bca38bc04104b615ec387c55d183d1c06075802a8ddb047c84746e582f613b2370c78f041d1aee5ad92391ad91aae24984a8832f16e40cb46a18aaa13ba0bec17b082202820bcc17d02f200aa34ec73d0b191a0e0178cac8cf731044204619820a04341e042bb85b20d7415d428b851605f48b241b38a0e06ca30bcd9f0646368a2e7c06300be0732266c651099a1a222e0c09d0399168e34c835325a1162615692468a3b0f7c1fa84ac8a37146c28e8143027a3aea28ece3f027e38ba28dd23b1c8901962b28210800f001c03244db800e464a26cc0070b45117e0038588842b001c10a4403800e17021f8c00708bd0fbe003867a87cb001c88c43ad800e4aba1d5c00724450e66003861685f7001c9524255800e414a128c0072565091e0038c88840f001c30c4203800e136a02bc00700ad078600390e883bf001c42341db800e41c20eac0070e2d073600381e083671c6c85841598986350a046c1e9069e0e6488f405594d212cc5334037806e130491f4037947a12cc51f4031800e082436786d50bba43a42484007811a00dc018805507ee05646ee84730d3a06cc0038431186505660468055006e313c61f8e07091231e2070c3551bd10236018869d036610c41fb8037076e0754232882d189e1b8201bc247006e361402ac3f5006100de0ea869d0366091c01b8431183900de01b800707ee00c201bc247006e20b46c24037848e02340ac8007006e0152046c08f011a1b9202acc4f048e35f4070803107c635c40ac928b00aa34f46378203075a1cdc3bc83e5194905661fc803182b209540ac803117ca076c0e6815f0e02147438786a102b200c45f28c4f08ca2f7a018c1df0062095c0ac8207179e20cc0ef4207840e056434e81b3086e43bc5d983ed0d0643ea103c1df0cbe09443408c6f25161aec2af8be1040d09460ac87010e1e2fe434383ed179e094461f8489176d09461d581598062077c12e883302b200cc34e81b30a36091c6ce856904261e043ac8431085e105c60e8d971aee173c0478c910159056601881df04ba0bec1238159106636120acc69d036610c40188159048e03e41f98251000e30720acc69d036610a401881df04ba20cc17d81df0062361463086ab0276056217dc1df006209740198833048e49ac17d838b09b1077e34e81b307de32ec1f881df08ca10a465243f187de32ec0ed81cd02be100c2348cb487df0fbc1f38c0a87df0fc462681df07de31bc34083ed19a211c465243f18e66076c28e81cd07de055c26843ef977600c413483ef0b2a1a740d980f9000e301421b8ca507e209443338cd08b9f085c3be90890aca2fac89e8d070b72173c6bb46c78ef61cf45da43c98a7a16d20efccb5187e31320eac82d03aa36746468465187e37ca0eac82d08fa119c6308c3f1af901460198ce0806307340ed83c901f2055c5e38c9b03be075402886c71a920f9c69e803103aa077c0ed81cd07e6) (ReplayFast.packedGroup 6 0x3b743d98eea872f0e5c5528a2d063e2ad24a1d08b077122660eb8898927f07d40f589b0927b00d40208e3e92773ee44198f3491873ca44198fa88b0b1614248854f118524e617d918691af24e419088d6927326ec19189c4865b0cb450984b5143d24de7f78fd708e23f8a49ac28724d90d2e1a5828f068d24ce177924905ed24be05c804a865b12fc2598a16819f033c0ed4113865a044c109492b85d61a2a494c1fd0a45249e0928c93256208f2492c1c9217d23be55189e491470f3c03445f7a552090a195cf37156e3eea131c5f711c10936451832b04c6228a121c24d04863542471c20b0b9122ee3d3831090ef49ec416c87704be20b245cc9b313ca0c944ed42238b0e088a199c4a7066612a2186c7a70619172633e862f1172077c12385c90c9d22e610585cd0c4922968d890d48b6b15bc2da48858c4a21262e485cd03bd0ae60e882b8905b0974743458fa0fa419425384a90b1e359a2fec42b1cc50cae12b8e4484730cac11b8d35047204b4958454d915e2ab42fe859b0a991a1608b8501110915362a68b6506a62e2233ac6350d0a22ea315cf090c5611ec66f462b9e1235843154553920a37d455b85528cc311bc80345fd915e2ab42cd866089b70a0c3d344c3808a067c0cd84da896f130c25a84b714d9130e5bd84c314cd119e23e84671fa915363308ab485bb2124848420582f613c202cc3f707ea08144b38058840b01641b482dd0086153401285fd0bf6081202cc3eb00b103be14782ec811303bc45c4059914a0b74021808900b6016403583f506da1dbc1ce86fd0622147441688e30ce920b641688f2914b23bc41f82dd0086022402d83f5049e191c45248ef85ba010c044805b00b223bc188492386e60a8248dc6032029240651a8a408b9745a417d45c78b8e172a415c05b24ae094441543ada2660eb2424c041123507660ec881a871b0e3442448ef8e1a1532473ce09173520b648088e6863720b418d4341868223b692e82e28bc70a0c2f1489586f21d72385c65309b90b761fa83eb05b9113e2278a4111da2be2227c755089d0b7638582dd1b611c2e477870b05ba0fdc1ef8dcb0e1a2294150829b107e495c649830d05ce0b9444a48ef8e160fdc6e582dd0536495c477470b87ee248c345865f06d20f7c16e82a10536239417582830c9e15e40da8233123a22943858d5f1a5e09ec6d38ce12025248e16e8923107e21ec010854d1b160114192832712fa489c14d8b6b15162b9c6848afc92470fdc48e88a49243404c78784892089247601084c1123a247e78889198596246248ecde31a9d246e01c803d1d291a1638286fb0d09239e5708b0b239e2902472c36d00490f262a283c8919f11ac81b474586a22ba216ec3f508560b741fb868b0c5e3b448648dcb12ce0da41ef865f004a15342f0842f083217ac01680450a8215e40da823311ce0a4437581d103ae13bc28e929300aa43743a290408a9b233c472854d004924661648a08903b3f5c55b8f3e8f5b10bc3d68ab71d8a20747654055804200dc02a84c11a71245e10580f7242a0a14015491586d217aa486d06d242d24168088ab71ec10b7616e836d1b020dbc87a890491e723cc478490585ee29f417649038e163e02480ca351a1e473c4eb88ff858a2b2247cc8f9057e0b2c4fb48fd992e3dec2f548f9944a0af45a148f595222c4c58583af15d523ce47982bf059627d2479cb41057a288a478cad3162122f631d924311791ee626b82b686af1ee41ab48ed864a2c42475d1cb09c107960f280ff0767141c1d942dd87ea0fdc16e45e38466124216ec42b06d2174c47682dd114a00940108d8b107e17a42f085e7052e10bc3d3827f0bc61d9447542dd91da0b7447388ef849e191a473c8e5220e480c87682ed0a8a44ec17142dd91ce0e344678369220e0bdc16e82ed0ae600c416c83070e6a100c248823324a523b62e980211b160ddc1bc8363098623ae452870b064a21ec57e88e995160ebc57348e7849e36f458048e5802e43ca471ca750e2a0b2c58048a59e663edc7c088328e8b096c67045e3a20e178a32ec8090e8a2ef22f1c8cf008a14d2018c5e30061014613080508c4f1c6c313421d865208720b7c72702dd0aa617f82a88b7b47f42de459d86d216721d4c53b0751147e32e851e89bf0da426f449d86d21272125c24b11492186391886091c307ac52f428b81960a2a325c7250c95237e042807f0b870da401541e18432078203cc5c300f123760f291a88b3f14542cf4627863e407a27ec4fd208d116e391862681eb03d422d48db86a646b226ed19709b90b7616e82ec91af0c9c50648d384ae09947b448d1a10608cc88848cf802a2b8a466cf3311972adc7db47ad91961eb46bc48cba022405c2438efa9193232476e84691f692326232847f1dc1231e1879197092921ee463887b06420c9c5c048c795ee2c341928a3e918b1c6c8b04535a32e14d2461c399095522f632a84a68f1f0c9418c8a60889b11343c748bb86f21cda144c289053522e607981cc916f2fd48bf90928497092c05548a5914a02aa458cab5063a2a92457c8b1115d22d65738ad706322bb218dc31b14dd20b64168a448f8322343e048b196c20d541a78aee915f2a545448a8a8f832c3c51f8af70f822a3a456c72118d2205a454c8a91cd522ae24984aa91533fc47a091771fbd)) (q (ReplayFast.packedGroup 6 0x1cea1b3c4bd0cc50bfe17f836680f3132403c451f96b249ca133c03504cd1476342896c80eb2a3403a89651d02014c4198ffe80d310cc2158068815f27244f08bd1136501a603480af00b2179c302851d0bd2174c4a5864705de0b644e6451d80b2360432388cd0e1e22e21c9c56d0d950cce28e887304ed02be219842b083210bc12080690bd20bdc0578d81073a0e6c78e86fb038a0214277827718720f741998b9b120a1c3c34d40af80d210bc2f085e708660a5c2f48369015e1cd417784330856090482f851f07262e6c7bd9111130d0e4e40e88a7120a22c41c986c10e99147e3d388bb061e08b42c5873a87c728643cc43e18176456a1c6c77f166101a620c83db085e01a41ce839b05ee1bf437d81c5038e13bc2688c39095d0cae8c288f2850b230c3ba8833071901a61ed8068835b1e9c4c44069886601a42f485e10bce0bdc2689209035a297c41f806905ee0bbc0758111077643d407c842f07e61064195819f0a9a44dc61c846d0bb224ea0d6cf1f1b7a14b44689252833f2274461410f929222bc4af40af86d217a42f085e70e6a02ba05bc0390dc101a66c084d1021e17842f383690bd21cd4388842f0eca041c05d905f20b202dc1778059052e0094140802b079e01a425782352221043e1b485e10bce134428f80bb0bd20bbc6c08735021e1c4482c905f033612bc313861f2462258488884df1442487440d419b87c60f82087c2f70336067c083810f09a202ec2f48735035a14bc13641ad8bc2179c28f82190156173c0158297092a0a1430e884e82e305c40d643e187c209da544d08309a1262644c830e8eeb1dd47ed438d871a3d12236c96508da26240b6493f83e224fa53ec2251b790f061e08a7389ae1baa537d1cb04621c3429a4a6d858a27fa351c0830d45299e37e871094cb44241e4849c94c30e3c4c6861922121a3c15a49a980b232c233dc6291b1518166589109048517160fa90a4871b199c7a143118622467470191af0e0a1c342e285b1071901d64b284e3041e1e043a780750b1319ec7404495850226a2145c2e3051608fa170c7230c09081e191831d13f102be17782f701d63c74904915b008a02bc14b826d04ee16ac24882e10b12081a188d19d044a0a041368311010a125252fc3f5149b0fcc13b417d89220f340be4a3d859a491251bc945152228d61668a8a945b00347028b1294570aac11b49ad844e26b23f9c5010fe5268e11384e08d371a6c4d14a2581da1aaa4c1c433052d0ffe4c183ff1ea2156c7a649698e6a13444b484ae8c37186c2534a238e6a19641c78004944317144cf8bc105c5287e04288df14370a044d748aba4122e6445544bb89761c541628a74933f0a1416f88de90db23e456a8b13058a279a3ccc79924a1153e2a791be897721b425d899f14a512ee4368b35097505f67bd8e090dde075c096817c9297191c387894a92eb264c4ba4005942e001250cc6291161256e4ad802a873301cc21e816b000a0e6250bce21097e2ce2509ce7f01ae3ada4e6c9490e1f2534419870f1c8926be1e082b0935b0ab427049ab883244da4d4c2270055268616589a0934f2c54586850515252696832887f0c7613449218d670c1e12ba4d1ca2109f628623d7c7af0a06141c5d445d99112176247fc8ff15c1268654f82bd1521267e25c84c51499267616582bd1675119e2338dd4887b2ce425a90e285530aa421e499b806a00fc7174999933206ba4afc89f12be035c55b8e9c92f725ec4b54999820e043c2704997816202d401545df8d9e1b5431885de932b438462a85450d41264e55688af001a0b2c4e649199232378a4c8c9c714de0b34540498f856600924c6c2b3093a0ac43868707078203ac5b8498b87821baa411c5f110452186430871f0e522eaa4a1c9431391154e31585528bbf07842ef49878e2212aa4bdc19f033607324bac97b12e9260e1ff85690abe40824b2c98312ca261a4c4c2610cf511b6740898304c225fa1ccc39921c105b681f846c82d705ac0b64987a55a3d424c2cab712c911b6805846d2041260e7b68f5b1e9525fe824901908e240e2467cf41156e3f6233dce851cea11b473f416b82d6233c241867a919f05ac467901692f725ec23b84791fb925ee7f784831fad25de37e89688e8b2c3c3a28af6875b086483280ab095a1bf41d6416da06605b480e8465207525d67f48ff508fa3f624b8c17709d525b656184fb157925ae00992c092d31c14386881a92cb120c2358f5e9287279c1a989d891633d9c55b90168e231c143868711103519ee23690068c4f19ec90a445f88be12422eccb0d13c228fc56f8b0f03da189a2aac2d911161c141a2435d92861762134c25d04d23da20e9c35d03a513c62aa84f0910f22c444349638a0e2a3a458c8b106460c54553495781ae41e2336c7250cd925564aa895692c34854359884092bf399406b8ea692bb126c371495786ee255a4adc11f00d12556085895492b3454457949578216069a4aac0b50162047c87245c181361702080c8330201235e18f8b469173235c45c495393ce276c1a889d8906b20d44ed461d8c3a24ca4a8c0b909b9253e71c84891d15253673b80d71d61252e4eb89e713ca26cc4f0871b06e307c41b8494993c227244f383af13b1251e4ed8d1113c125164ed89e11c2e279a3e2c9db13920d544f347b38f8a) (ReplayFast.packedGroup 6 0x1ebc1f18311089a0e5c5418505132102be04f842b015e15cc21792430aa502be04f842b0f59027e52f803680d305a4180405194ce186c0ec4037806e027c2d38069000a0a441b6856d06d217842f585410c9e1a244c7805104461bac0eb9100813f00dc002856d05222994472406987e600da028d1c121a900de0028051006e0fd402c807d05220da42f38025071e1a1c37582b109ae43ac15a40378bd200dc0028069099e24ac0ae40759112258c5874069800a00dc034815d05d60434172805105220da42f085e708560a12034c00506ee0d8c0288cb10ba612c44a488f51dfe23d4430926f0a4e22244078837250d01461b68004806f00141bb800500a20bac658829506d201a403a862f085610bc2f583fb015e0f3401b870e80d3001402882eb05ce15cc1b1836d06f232c414a8291069a174c1b484b107ce012c47a89490bc201a40d6809e80a3014434580759962191c03a409f945e1f0418d87fd059a1a645734051800a0db404f84c91c2a197c14a829106d20f9c1ed842f0bce1064028845d05e626540e882a4813f12c46588075800a0d8c1b683790ba623d44a4806910f60b34474800c80d300141b1836d06f20d342e9842b085e251c49d88f5146e0b34006850515ed00162f480048037006c2a083e4800b01a41b48075000a027c2f5861505da033c0868105010e09b41138495005602cc14b40cf819e01a41b48075000a027c2f5861505da184430785e10c9e0e3c39a81d513060e3c15682af04da287c0ed810703fd033e034836900ea001404f85eb0c22183c30985e10c9e15cc6c0839b038a071c0af84ed01fa10ac06740fd8956066c25740cf89a22e6c48280b7822e147204fc5ab045209ba002c07500d203f400280870be609b410c80ab09f5001605b806906d2027c2f0864f01fa1cd41f9800507fd02de0348369013e17ac30a85e10c9e03f403a857304ee09bc03f823f151201cc511409f885610cc03a80fd00d221fc95185ab021e0bb41208297019e041c46f808b013e060c43f83f5085e432482f91411ef64a4c71090e3096602da067c07500d221fc951807f010a03f42d5810f05da09bc10c80ab03fe033a087c5ab04de08b42a28a21130503f603a80690ae6259c6c091f1073618ec43f8bbf038e4404176896b047e0d6203ac42b08460da403485e10b1215cc0b5862f0c9e135c03a84cf21fa432434385d90b2208d41fd8419085e020c3cf84e1252604142a9407586d201a42b9842302d618bc26b85e10b12193c4b385d300b232c40cf82e901fa01d42c9849d0bb200dc149853f021d01d6211836900d215cc0b5862f09ae067c17480fd0bc2193c134858900b232c44b385d30b2208d41fd8433085e12c403a419f86d21784034816b0c9e108c16b8233033d0b5e176836900d217842c4816b0c9e15e42b984230c5e135c32f8593036a117416b419f80b224bc176836900d217842c48cb10ae6108c0b5862f09ae193c4b385d30b2208d41fd84e1086610bc25882df00eb266403a416b88460da403485e10b1215cc31d887f177e184417688450b1a067c875810d020a042c30c816b049e0ac445782930502230c01588ef00fa257a0b5d0ed0c0a22bc0b5843312bd067e21180690ae621fc5df83690bc2162402c819f061a08c484184d11d2d067e034857300b21814211863b10fe2efc176858d0c222114921838f06d217842c4883f033e22bc05d894b134a198a2c6cd8123e20e6c3b7896b038e20822c4c5890c5e18922c4c87f2119108e2a780690ae618ec5df82ed004a36048f8839b24120714686843324a501d602c842300e906b620c81ac8a9f259c01244fb8e6a0ffa1b3c4651d810cfe042826c83971c6c362416d8e360d9a034c5e900d105ae4eb89e113b6279c4f288ef0c8a07dc6144075929222bc03a410982d20cfa03ac4fb1cd501a6215807502da01a40e5842f0866106417b91f106d204240b58c39226e25d2142c7ed14c2009203ac3f5039605b42f3806909960fcc302841908660f6c21791f102660bbc92d845d00ea01444d588af050913ee06b8ea8839705b4034808704ee0fa41b4816d00d2021c0e58e8f02ba09dc2f085e7085e0f7420c854f132a05aa0e5c16d00d2021c526416d8bd205b434583e9085e0bbc0e5861f02d5072e2d3891481533e2c7dc80a91d4905b61f9873107b60f9c21786b9099e01642648d1d0cbe0bbc658845d0b12072c4b2816d194e1dec39e858d001a141c28084fb151e312458346b994be172a356c2ab0f091a1e0e481d70c32056a342cc5305ed198e1ed842f00b225a4699819f20be22ba16bc3db07be34cc16b446d94b649f216bc03705ad108e44487c084d308cc3c4417184d23a3412f8e4680a311b402881ca82bf108c2788510821307e4084905f02e201f40af42d79bea20cc3159012816f0b5c41980b71d6118ae2af8be10b41172e2d9868a819f4824067811087ff15cc2e5863a80a30ffc4b2858902da2614271821300a245dc3bc85311ff23ab43ad8ffa839725942c4897f22ee3ffc0e590288a5b112c29645df8412177a1a5c6ad06950d06258862a813b02741a045d986d21ee22e8c05f1455173e358893487530da41d445a5841a1c0224fc11d093d162e38d86b884930c7c12441298a7a04a22a6c5150b4914be38685d08a5b194c34344bd841a))) (q (q (ReplayFast.packedGroup 6 0x43e05582ad09b1003e007834b021e0a161e49186821f082c04b810f051e02ec44d834b052609fc03e804d23e204cc65888af0cf601d421b8ff11e8239ac2af828485270a4c1a5c10f0416025c007889b16960ba403d827704da461c11391b506960fcc747400f801e42b4055820b109218bc2bf400f8156082c2e4800f05270a3c8f88024801f02ec087828f052609fc17491250a62093c65885d100b605440074531a3e222bc218865f00ea3fc47a08ff30abe486a087c69b0ce20a3c1768043012e1a6c105861500fa00ac21282df021d1096055820b1109043e04b8043041601f401580f70d36133c07180bb0cbe0a3c8f890c9004a0a0c32785791326043c102c511084a0812087c6e50ee602dc298810f0c563d0234dc0bb051e1a142ba856f0d5a021c05d887f051e1a142ba856f012e02e435682ed23e21a6c12790ed00b60c1c26e46ad851e47c413b8cb10d37009433dc075051e09fc4578431119d19d628281eb197a42a40c94031815600c2338c4cf02b9198e00a802306c1125e00a849682e7203c3b4880d0f6205cc0c946598c6218e4248457d800a0a6224bc02314350d864d185bc81c3141407040df898a238440888430be2205440685050a261c8c18f87a90c8a04546f28dcd240241ac24b83610afa166434a80de8c7725f4914889a82e745240b9461b862e22b2302c3630c0918661fa815a88bb132c22e419f88fa11fc0cf45258c323bb429283e91de9149630c8eed0a4a10b474945258c7638cc30d8ef70ab21864776802f082a1494777463b8c320fac776461b88563bb430ccedb04f63af2302c3290ca621e44bc8cf5045a18dc31787fa82af01ec0ab45eb9d92180c7634497870e208a1a1c27f0686074424b42b5856a364c79945e780f602040bc438f844e26ba1c4c00505350d660c1882881570e3c1c48025015608641ac45e380f6020401545c58da21b5c0f045af95660b1c4e945ab8b0e2292250c4a11a7d0a7613c829c8b5312e494145319fb610dc7f84011814a01b400845258c06035c45b444b8896149415f89f1087e27a2292c9fb087e2872225c99d057a0b2c225449b90c21492225cad1087e2c72201c687056d0dc6248849b08061b9a101c67b145904a62a58128832f18d41b840f3889614c2067c565032d003e00782028187140406140a18142033a02fc05f0d590276079809c846f08f42a282090a7229cc11b45a783ee171224fc49f23c90a2e00e828a8b2712c4473455184821812013c02711550eb610483ac82531544094454d8e3e15321e0c3690781164612089a08b1b0d044604589a40a20aa2a9c20b0bc5151e74d88331d410dc61bc83708a63194c287452d8cd21b22293c50509ff32f42118e61101e174c13c876911660a6a061c1f10982030a18dc5b10d95067e0cf8f031d9620cc765825904b614c20cfc3e90a4e151a0cbc08f250a065c2dc831b09fe067a293c527085a3a62293cf150a5a180c2ac80d7005e22dc293449580a612522a3c3eb1c75114e130805300660a14109909f22ee114c0f687790e4633bc90c453f8286097414245319c760fdc78a452d88563c5a293c4151e090c2e0eb830f10710b5e01580070926304416b412b82560c2a213d109084e0c32290c8ff13ad099e01a82668a3b0da403e889a849702cc2d24101956628f44e7400f885a003c12580a302010a368b8828c84d3158c13442af855e37d227dc4cf02ba07e4268c15b06d2020c08f8377220512be1b480570a4511d6806902308ea3c021f1c38307c512b63a087a689571e542e04497a306211214bc005052d102e05182a0852f18d414b875c87c71a7c28a849686e30f8c3ae40ad86e219d201cc2170f021d643bc87d3007216e4047840b227a02b42698c90892b096484f445f8ad200cc12e821288b301140aa8b9888a7157c13086c7194d0d762af86c719a5099e301855904ce14c41ae44238d320d4c48443ff8ebe237a1f8c2ab05310f8e194872f0b5216bc4ae43998f1a131433842e3805608ac171429786520a5a1c9c00505410dc619485470e6d0d9e2f480bb17f50d6e1378058863700e41ad8cda862309044d442d7895a12a437e870509de0fc215acbb90cd619a47b842af855e11fc1b342af9e8e11a475f42a590ae14b214bc5470e65077e0ef8938852b18a43388e0e850b00cc8f642698d86176a12ac72506e107be4ac8ad883b31bfc38386e2835b23245e5419f8aca44e4942419ba032180c80d417d8bd222520b8c86f04ed058642f816082d705c4447415f94ce12ba08bc91b2025043e4698fac814307bc05040cf83de033c0f68a08820f2bac56582c513b103f61438298819f07bc0508a68815f24fc64540a183ea201a04fc40308bd00de2b98658800b17a421580a1006e16cc1b485e70bc2027c8648419000a09dc042807f085e1e7c14a829106d2150434582eb0c5e05f422c855281531e643148b388143001405782eb000a0a4401b809f015e0d641b6842b052a0da420c842f0e6a02a40438e8f124a04140868521014200ac47e8227073102a621785e70bc2001405782e506ee0a4401b809f06b20db410c80ab08560a541b481ff019e2e6c6948d1b210625dc4558333008a073c13b83930b56095422982a3059a335434d80a8819f10bc0028377006e027c1b6842b04820da445388b1120a) (ReplayFast.packedGroup 6 0x56430980ed09ce015c53884590ca21894377804507f5015e8df8a670ade0fec0a8805688b3144c28c8b93005e188c0db86f10c7a350a228c02f0c4614640db86f10a2612c426584c914e2350c5c9440d971a10348414159805e188c28a81b70de2144c25392cd095245f438281cf09da2e840ac8a78883b0d4c180440d85d200ba204c097015600ec3004217859a2dca0f0c5190a262ae2055c097015603d61e983db07be085c6c18bcd0a2e144c69d8ca30cd6050c6538803098d02ae0558d6f082a0fa41f58da11b6a2f4c95c87e70f06329c65440ab815603d412387dd0f0607843388d94848f18ac12341e181560784123c3f717990786055841c81eb02ac6c782730fae1f8c95c8d7501ea10646ca40f59b1e09cc3ee87830ab2328c66d825f1a7502ae28c8513085610541f483eb1722026c3eb87e32572373c3018dd2813709cc3158bec812f025c60d842b188610541e983e9184e308461e8409257d025e0558477186e11946158097184207843f387831826300c5ea83dd1879025e055809717fa00bc04d87d70fc611dc2328c3701ea30aa04dc09b012e2ff4130862b04e630245d88c3d04d6441a04dc0ab013611dc61b409b8156026c3ff87d303c2119461541e1812e2ff401780f58c2609f461392bf085e310a04dc09b187a04cc05585170a26131c3358c128137026c1ee8c20813704cc0f08bb101361ffc39c827307ee30f204dc09717fa04cc0f08bb11826054402280ab077e00bc1b484b10a2e144c26384650cbe19ac6158c3d2422184c07680f50ade46fc142827d246a12bc04d852e83c300d431587dd0ea248bc601825d1825069630680e508a102ae61880ab1886158c04b8bfd07e630f40d28bb102aa0164120860303c24aac13941e1881a069661883f3187a32cc3e487390c560f6c61040ab812e2ff40178573034a1b6c36786dd0daa30dc194846b18564844309921309463084055824703c230f4604855d04c2000c20c8c26834b00bc2b9809717fa0fcc61e842f186e11ac61586132486484c32f8c211806304c12f860e812f11640d28097186e117c61084d5090a306a26ac51907d62ec4215841517ae310c61387d70fc64afa22fc3db08b3025c61b847b1861025e04b84291835025e01f847f1862025c0d2c3f31879025e2ae842f082e310c2e48c26805f069404b802f09aa10a41f38c3708f230c20d2c42d012f00bc00284d5012e069460d8d95194611643bc845f1a7511663e9841b084b4afc6ba41a5812e069426a84830c7232fc21287790e7218ac1ed8dae884b117c6a64097812e2f340d28d8909aa11e41fa8d82812f069426a84830c720fd45f340918132025c04841a5805e001426a8431082e310c60d8c270b724afc3f387d30f0620bc2448bfd005e1354238847d185630c4601802f000a310c26a8827182e0694609845908be2ec2204d2c50fc10f2e28a85170a262e742848b9684c3146428b83ca805f00142b3802f07ce0fcc1ed83f51b2a35bc6c78245179900be2b3800509aa00bc7008d9507a60fa41f58db71c362fc4139855b0cca1ce44128baf04c23322017c5670a32145c0178217084a0fa41f58db517da014c1e287d70fc6102420a8dce884b085c28c85171ade363c1fb8bcd00a60f143ee8783083b4a24651421787a60f746c7402f8ace135433d821707a60f7c5e684791b12105c0178d750a32255a10bc4d50ace19ec10b8d6f09aa11e42148dae842f19ec33285610a32145c28982730af61f743ec87d70e721e0c40087e3104a131c20485a1090211e40998241042e0fac62f8d89084a43d210bc59507f6085c657841d197d19ee6c183d307d636a41228be28acf159c33d46018c0242ea2b3c69b09aa159c2df80050d5a374c24184171c211ab62b385bf007642ec3e4873904e6368420b84831b5d19ee34d803b000a19ec1f983f51b6a386c5f690bb212e18aa33dc4d50ace16fc33d469b89aa159c2df83db09aa19ee23e8639082e370a338c7d70fc6106495c8d74812334140488d748c7311f4963460f921a09ca300d09704e5135626a80051c451356667860f0c02366c31c8dbb09aa18aa31cc6011b36183c419826107ba387a315c5190a2e4ad2300c601085a311a300c60f082a18046eb460f97ee183c1fb8e1e8c1f183c1f58d9a8c1f1e8495d860f085a366a307c5d10836375a2e8c5190a2a16e420287d30d7917261dc87df257d171e30187168207020c03e81030dd9151e1f483dd0a8e171c06b85c91e563cb467e8f388b9320cc7de8fb3092b159424a45c79cae20cc71f45c186f243ac2aa82ff1115161631c863109bd05ce2e981728aff169c433455f8aca2eb21b8c5e9251904e60b4833a819304e409d80c8815702ac1b842d781560b5a257c0ab095d12ae05584aa8a6302ac2e041df8156077a0b8c0ab02e1027e055809e806f02ac01b44d9815625ea261c0ab0b09109605584c2811302ac04443ef8156171a1d5c0ab10f908560558214869702ac1f7433381560eaa17dc0ab05f50a1605587f0848f02ac12340578156015a0edc0ab03b5075605581d4839b02ac0e6400781560664450819d000d082e13b842d050a16cc8c3860f0c2215bc9218bbf050a003c105828f0d0a011c05d926912d6039c074820509da02dc1f9833317362412149c62f08490a1605588e30509)) (q (ReplayFast.packedGroup 6 0x48ca02bd18f00ad064642b90c8831712e4950418988f6121c7e64185891e01ca0bdd2cd0c2638220acc6eb228503d6118870a8193400c4048f8e81573b0c2448f66813f02cc14440518a96014204dc03323a9026602380bb23b1025e04b8e9f1c8a3d247b28f5301ae33f204bc8331cee40544a684951ff9025651e8b368127009413f829881230a8c17e84d68003000406440798002162a030c0012401017600091a480af00043b8404d8002070a01bc0010e8d00c6000881e805f1b6436981d480170fa41f58276800f169446340038ade0bec2484001800e0f740008ca9000200c402680010062001c2168d6f0082000c6d480051b6e00bc340800b1b4a184c0c291871b421adc0c4400b800200c4216846b1add001e0008031006e002c00080371b6a001c61d8ca8806f000c01b83db197100de001800700d600dc1ed8876806f20cc07a40078006000401b800717c500de001800107ea0f7c6d4400787b62f4a001c00308fe000401880f50015000e01880030156000c0188037000e067402b920902a20f4c0488ca3179a34ec3f3803304ba1e0c018843322b2365202bc031038a011c1b481a500c200ac076805d0842015a030c03707a600dc017805d0c260f3c87040078006001c1b48031008e12c4030811f006e00bc0d280791946017420d81b70866184c870920701da35d43e98d9505ae20bc2b2809f20ed01e625886de80bb01740174061806200bc0498099012a0a14174921100c210dc0488d7b081a347a030c5190a2a145c2758b8a800f00c45668037000e0f4c0178031008e2e6402ecd7b05d2347c20681b6800f00dc01881a10652001a02bc4eb258500de0008031001710b46b740038006002c018802f240e011c02b82e9006e07140ce8b9903fa0bac96580310a26069420d843321ce2aac6ae8d690ba2327a02bc03106d203b40238001012600ac0308477009b10c46d74037806200bc30990e106d2481c02384b1000201340cc817b09ca2e64352805d006d0136018802f0c26438400081cd050a12940d1803788ee36ba005c031086200da001c03108ca11dc2188de08003000400580030135002e000805700f20efc018802f0a32145c02180970016379c640861321c203b41b48c93000609841e283c319ee01342bc802b047a021c566400b84e6000e0058057006210c420d8002812f002c02b803102b2121404b415988fe002e00081591b1e06ec139400182b200040db87e10faa062a000c031083610c402b80010007000c0058dc280071f5c3f185190a2a000c2958404801711dc6e440018062106c28c85150a2e18ac1e283c30016000429483b90f921f4c20383f717b1015e0ac805703222f3431581bb8fae1f8c0dbc0310866106c2128d948323015c0ac80310866106c6ca8d75257e1f843ea827307f2363a02bc0570fae1ce43f187c90f36001466492bf0f3632bc0c2c41b00610566216803080f300c42168079006206140ac846f032106962188030830b06dc03c8d83030a06943f787d50c560fd45e64185830a00ba0dbc0790062118c2168191886236220c5c273048e363a0c2c2e91a3d056601880ab885a317a03cc465006211ac03c8097886237da03cc46b08e601e40d287ef0faa015a03cc03100f210c401782e91a5501e6018843118f5015e1fa83f3013500de23f847718f500c602b842f082e00dc01880ab03c22adc03c809708fe32e204bc0310156025c6358c870ac616fa03cc5130a322e342658a7101fe312a02bc0970156015c01b8031076e14642898ab906da316c0c2818b18f5015e28c85131722085c50840378a26146428a8b8f006200dc20b8419171a02ac017805700f231ec235847718e231dc22a84a118ca10241f98c8080f3144c28c8515171e2e34055802f090a11fc2398de11bee11542508daf07e610247054057806202ac64384851c2100de28a85130a322e3c0bb8b8d006202ac1db802f0c461bdc0db850d172a142c21d81af1eea06a42e9834d14e207ec0bf8b730c362d52018c031005e00dc30990e12586015c07c80ab076e14642898981172a027c0ac9137087613bc5b385d30ae60bac44886af03222ae482f8078832306dc37883b282b3144c28c92c301f200bc31186f7037606dc378850b15720644180834d0799027e2898519005e184c31186f7037606dc37881771b8a2ae420e8b66806300bc01b861321c24b0c02b80f901560edc28c85130d4e100428481cf08760ba42b982eb0daa1774018832914ce1244189809f256211445aa403781f2015c96183cb22a602ac1db802f0a26103c60084e909d625c421d86fb0e0e071407480370e060bac08883a1008a2aac0ac440fa586015c8a9850b03c20646961850909e603e401786230dee14640dd81b70de2144c20781910ed621643648b94881f4b0c28585130a122aac2178db08797454c01786230dee06ec0db86f10a2e144c5b484110796142c2074411a2a6144c28b8b69005e188c37b81bb036e1bc46008971173a103e20e8aba881b1f940d243cd85d24b2a0acc0ab012e357469b8c9f17924ae412e86cd0fcd015e02b85130a3214545c7841113022e341e7889b0a32144c02b8b8d079a10345aa8515171e103c4c080f9005e29c4327845880af144c28c840d16aa14545c78417081e10444c08b8d01f202ac1db802f08a2) (ReplayFast.packedGroup 6 0x1da41318b13073e2db457c41b182622c0c0d88b131616181c1d641b1873e0eca09cc13116062c2c28184b30272074c0ee8af915c2448c40887f9037e0e34584413995d604c45818b0b0966242c4838263053a2c4a098c3a116262c2c09884bf061206e2098c3a116260e7c585850303060c2409c923d076604c209cc3a116262c2c1cf8af90a06448c4078769101a1fa43d8818313c6052c8418aeb19e20b3c23082c102720cdc0d880d30dea19742228afe87670aa401243a19616278c1d0890703ce242c1318aeb1e3e2b841d984490e0606e4693837d24790ece470880d100a1db41d6cb0906fa0e321d0cb0b0e3e140c4f181e71216241c25f81b90e060cd457f83bf018a31448b585f915d62b441b18f1f04fe189c1a1438f86c609fc2aa438d98fe00921c0c367152103de002807d02a2053444d833301ed08c688f90a922450406009801d046214d204ac09502010d962f787292389025604a8dfe868b415c59382c114010cf68cf84db23390cae42e919c8653119c49b43158d1606e2189c5651c9d0b663a48742854b0d9443c82d9233608b482a86b1054903963df830301ca127a186c4bf005d0c263978635099905e629e854b0a8a359c1d6412b86c60b644be92290256011c0bc8c7d09b90c064878a5285ff008c51242fd8972474488785a883430a640d0829a84bb0da412e90fd0d41006e397801a80bf0d8c02f414b8296222a04fc5e1013d0b8e0098a6e82af042c27d412d825a228a090c12102ad0916009838e8253195409441ad8a92091204dc6b103590106020809a841b0834171428b80460a2a16bc32909590a761bc829684770da433741b9961a06e4549823b162a269c16b8aed25322c444f2869902d20d4c8968c830146174c730836d05390b5e4789185253108ee11d832b1b150b5690783d70cb6195c17f423b9b1606e4549850315da2c444f29121101e1da42f48169073e290c8d380a31245052e32d85c0828f1cb452c80ff0a0607ac0a580d7028d06e66c08d8a831f02ec1c941479022203c3b18769028e06e40c7417585ee005478e405f82ea0b644294055805e11fc0e6405183e607b45354019849a025a00ac0450092011c00c80150026226c1c9836d06f2015413682770b661cd413b85b3000a061414d85b10482297c1ee809700be2e6c6c6805109bd0156023801300320054450889b01f201541c9837906da0d8c002829b04f20ae202ac045002608ec00c80151136011c00283931b620b948418cb100aa0fcc12642b9945e0a565168267050a0a265458a91059a2722142c50711b5099e4ec8ae7059a2baa122c5390a8608cc186423b848208862fb8cb0803718cc00d4209846e0ac20fdc3dd012d07563cb8d631e02120481141ad850e0d120c4cc4912d61b920b9c6131095056671f8ab71cad053e83288eb1a6904de93f827f057104c65858af919e23452025c505009504be0b988e0824f1a7441840f78a620a7a078cdcb036903be1f4868a81cf199c6e840898b8a21fa039c5a700522ac2025c1b9026e1d5a017cf33119600bc1f58e5c805f00bc7e483e9119900be0178fcb00960f4c1338fb6809700bc7e5859500d63f041fd8245210100be2e9802f0b2a01ac43b88a6805f10ac7e5402b8056012c017807301ee340421b87aa80e700ac179404b8056007c9548241044200bc2a382f301ee340421a87aa8057007c954822104e6007c9548587047e0884015802d85561614105402b803e4aa40028299005616cc1bc91868057184c216802a8007071c001802d03ae012c04482f28097012c001802d00e6073421682f30bfe187c7e3407380c6012c954822104e5012e1828003005a0bca017c1cd09e606241f687b280070fa401680630412000c09792a9044209cc059892f092500ae1f981ac80070fcc0318003029e04c4078802d0359000e09380031a7e15bc016802b0d0206b2015d109044a01ca001c309000600ac33e8005053200bc1b6873480570c14093802d01de053c073802d00c6161c02584e104e608ea001c30903aa161c10480030b9a0fbc093806302b200ac059889882b300b40ac826b125d056610485870612075400185cd00c6075c0ac40e784d60162016c063029e039c14282890b0e08f4182812f041207ec01683f3052a109c825805511990a5629e8557047a0be487082951e563cc479282d507710a568488ab70ef23e5c37c8fb483f70fcc10480e700c600ac1429143050207ec2b68dfa83f7450c10481fa8513450c104857107da01240fdc02b050207ea142c28501ce053c0318209008e2b34015428584d609ca0a7c587083e09ac4388587083e09ac139814f0b0e107c0e3826b041202cc4344273848200142a3426181221baa103c041133500f601f803d1a3106a645081a8839f1e1c15b41bb91de081c0e741b7837606da12ec99509d5091e25b8a75059a1c5210bc52f0ddd07ee954914311d60f0486691788087010c150404d82d201343da833c83c30e141c08383168d073e4f28a0d062a27f20e6c1cd000a3ba20e6c1e11c623aec2b281cf07d20f4c1f38ee71dbe3b8c0e6845283c33aec00283eb07be0fdc7748edd1dbe171c77341cf9dba2adc75d41cd8cca45da0e1c4bf052906ee52b832511ad06de5578b64834b161c2b684bc833b11b4446412b845604aa0ccc38d0e7e)))) (q (q (q (ReplayFast.packedGroup 6 0xbba01dc0050075054e07c801f04420ae201dc29b050200ec28e805880770a84175829b04f2489c32480f912ce00ec12182b9039e04f6267868880770a6c1408279244e192400a89670b0e03d48328d6700760cd424c80f903c6054c14a824d025324642598129140a0b2450a4129858e0b2c5bc40ed946a272201dc96b255100ae21e91f10975000e1f98e21233a00142d885b3007603b4226802f048e04f4094822704d600ac001817706d607fc19980b90b8504a624b849d067e04a209ec5b3005e091c00285b1002a2634113826b000605dc0d081ff0666170c1ee82fe81db00ec71080050b6216cc043815d124a005426f82b10dd6089c3868707030a04f431080ed0166170a09ec015049500ee002803b010e34c40ae403b9c42467400285b10b6611340178247066e075c10381cd0756184c24e821904d60a6401d834d027a0ed453482cd13810eae1ee84a8866f137c15886eb0a96184c00186ff066d081e0028d30800f00542708023000d07f60fe80870d49043e12082430536043c88441f38556137a020c1f313a100f6103804100790e864ff8b6317862d7a1b4c3690d4503de1b480f6871b0da449442a586d20a9217fc36905fd0e061b4865886f70da44ad412b86d204aa19ec369067906261b4818883230da40c841a986d206a210bc369042d0dae1b4899682070da4081420586d208121b0c36911410c6e1b4831a86a30da444d415f86d2057a1a2c36910b5006e1b4801a866f0da44c3431586d2130a189c36912a90c2e1b484f086130da435542c186d20eaa13ec3690f4509ee1b4864e84d30da42c1426386d21502130c3690ddd09761b4850e823f0da408f421b86d212420e9c62911b900260e98e65001210ac73740098436023c2ac81d31cca097471486031c8200243be908921261054733425d885a227a10dc3e9113d074e10d8e40825f04bc2c381d2825f04bc2d542458c3e09f210dc27b1ca9023e7d7808f054210b410d8fda811f091444e84331e8610ac7ed856b1cda3aac66d87810eb210647f0808f0d0509167a183eb04f63f6a10ec7610629086e7a1827b1f5d06ce34c81b2840317b43c9416b8a0a14b447040ef86d218ea029c3690bce014c86f4049809207e407782e90aea05440a981fd038a10a432f829d05d60f4c1f48415219209741a380b7001605ac45788a881df01240a980ee8093133c10083e9099e1a2c02482eb06d200141f5875f0a4508061f5815c830f15a418940d386f216142ef83f080af034c0c3805680e30ddc038407b803e01ec1b0885d0489059e0b38e7f1c6a120473b419f9242067c65b4167833e253a055c16701563d220f6c5e5169105ee328817a83bb180c00841d38cee18bc087830b04c106c600a85a4828300141ff4001828200020d3d0ff0fd644820bbc5510a8d059e0cf8ebf09023d420b2ceb30c063ad2056c1eb015905161a28b2314da0d145b1405385be1aa492685e2806b0104848401987e600141f4803507ba0fdc00c403587d20fdc1ee83f3005e188c0028145049a39147a98f491eca014c01a4145800a0fcc1fb802f07d20f7413d8e77006640547fe856500a605141758fd70862106c80887b7200500d62b180350772086c218841b0f9a04ec7b08f5721121d4c2dc8268828b14fc9168efa82730fcc01d802f027a073201ec03d1d7d00ee1f48e570272389c01d8145085e105c7318e590ac6023c2dc8ce710520e9c3e481830d6e1f4c8e484d30a2105160a280051cc505161f481390ba6051421d41399cae10c409c4145882a395c20b81399cbe11dc1f9802e82630de42b691f30dd104be32990d482430ccc298829a816b0014519405782d201348a48056815b04bc1d7408d8b663b42040c9c913c214144f34071821607e409081a70102087202fc36b10890176043862c809700141bc80ac802304e40988a4100962b8400881b901f62c2a008c131009601740088a91215e2be46af8139026229044f181ed102e1f0c40a80c31615012e02e813902622c2c6a7850100962be468a844f02722c2c28081311a9e004454890af0ca62be4012805f02022bac03885d3244e01b605a80b10e15017609c804b15f20d44575801115220174012800507b1012e0bb8011827204c4520801106aa0d4c57c8aeb05762b848f789670371004609c85070262290407f818300ba278c0f6890b120e0da4292896b241202345858d4f018646541318811101e2bac3b1876905760dec842920d00962b840b1816702ca029c584814523de173c68692cb00da00440dc86250b4a08043e880491e8632cc79e408d80ba04c452080ff0a4a060c0468aeb004a00548ec8342811b04e40988a4115f247ec0dc8721030648244b5850701fe02346af80150e15017609c89e3026229040f6834d06da0ddc1b18af915222bac39080ff0a0e47ec0b486990fee02340dc87671abe194c57f80c500b904e609c8af916260d9c54881311482278c5858d4f1eee051c57582d51abd04e61b78b12826304c45488b0b02722c2427a89e303ea042c0d88af903a62c4c0ee81b910aa12fc1ea862910222bac421816f12fa2b820eec13102ae2a420e9c131070106c609881779b022a4209cc131152205dc09c850b20c104e60988377152104c64f1890b120e079c0988b03027206e425a81b115d62c2c2818855101e) (ReplayFast.packedGroup 6 0x147de86031e56096c60c8fbb07be36fc7d9410f87d6033e0878e570bfa38fc0878e57019e0fa465840cf821e395c067842d1c4d033e0878e570236396406781188237043c20a8e56823310a472f410f876e0562083c0590011038e071801a820318d43978d4481eb1c9417e405786c6015a078c353036503b60028db081cf132c0fe405d899e017202fc6a900bd037e2b7813081ab005c17f40cd803a0b8a065c01b1b1502f61398276815f13040a3407384be039a020c01b040500a601485a7008201ca056c75f03610246526815c80db19441304067877624ba031c19b10663dac3018f6880af34342e7821a804b018c01282bd00ad009603188e50036019c0dc8883004a0e441ce924f1b0247c40368e1d0102004437e86fb1392240406f84c50a4233d4056810680cf20f403182bf00ce1654472801b1b0247c40488a1d11e624fc4e183270385019e00d88f3015e1adc033806311ca02f444189db00220e746c091f10736387437e86fb139224040e3837501be203429087b119ea0c3c0838943059e47a205ec0af0e36018c47282bf107a36048f88a1d13a624fc02c845713860dd444e881106a6052450082bb13f502be03388e500da20f4048d24f11f101b64f3836f13b5019e1c8802480c7018c033899d13e1019e00d88f300c6019c03682cb14a2112c031802501222394033805900da018c1658a5100de002401282bb1b022c9c1a9859080db00946c08063004a01b4048c36f11f101b64e58067136a07c400d88f3098a018c19389f30b361c9401283750a0a204440680af02921ec4379864313d227bc15d908313d60b3c0b483530675019e63a802480c72b3c4ea88e5003606e40128c7512021e3440687b104aa23fc1b782bb073a36041cd886d020e1bf454281c70d3205a41a991a30675015e1628010809b07a4393880d0f7a21440b58b8280771c6c0e9401b8036153a011caf3059a277200dc02300360164026803b00c6019c658805680cf18bc31b82e702fe1e240d685531b55015e00880630ca601343178637012204040038057042a00ec1288967003600840be805922ce0b644c989530e8a01b40d784c10f8e10bc06b8dc680c7015c026862f0c6e024410a8967007605f4011862320ca02f424b824f093a176409b871904f20334033837706c2470a011c057009a008c33c867f042a0f942fd827a8047018c00d805900760fec1db8022817b372c34688470506098a011c00512ce006c0108023098224647888b0a8047006c4b380a1009a00ec0be8a2d0042372c02c8623005e20b4008871d1b8e04ec6c387f3002a008c0ce4063809a00ec1d4806301e209ea031c04d00ae0ea433c867f07ca09ea02bc04d00761c1c02b83a900c606d413d406380760f6c86440578076015c02686110036259c01080bd019609e4140828304f61ad411a83110022018c15c80ff01d9018e1bb836100c5032e05e87070d221bac0e881c90196033451680210c460c4400882670e3a035414c834d06ee28bc0c680ec81ab28b4008871d0ba610cc21781e5035203b205ec27f06c6260c61140638a164a3a02bc03b0235006e267868702ae00ec26790c91b9629dc0268623056e453437582790506006c03183350092162438c805700cf264c516801104ce01d483180ec8093057402483fa80c70f7c1e8906500ce0574328800680af04a4481404d80761a2c267804c804703d401188ea809b015c4b3802100b200ec0be8a2d1c2a0c4400880bd05de0bdc16780f9002a03ac0a788eb1316138413c828304fe018c1338933242a078429e815f15ba02840c78699115e03b4004804d22e6035404040bd80760c44008896702fa28b41b1837704ce03b451780110a4e3c4202bc967004200ec0be8a2d1c2a1cc424b824f05660adc09b801104f202f40eb80cd04ce04641c1869900ae0d341bb80ed145e0134730811515bd015e17781b105ed00ee01d805705ca15f401d805705ca03ac174801512ce0a0413f81b105c64854499861d0a8a14f4002874b072610b40878a33055a264c1a58328821f16f434484cf07c1015e02b810f051e0a4c17b410f8076043c2b7867d0c5e0b9c048849d05320694111410f80ae0fcc3448c6d0566088c05c80f480af04bc4b3805705ee0de451682530c92043c008826701da3984788410f92ce015c17b8379145a094c3248139021e259c02b82f706f228b41a682530c9200ec167815313a6280450581e90279054e4b382c715662d8c0f3813d8d320ce43da881507ee259c0ae84b11c1e2462087c96700ae0bdc1bc8a2d069a094c324803b059e28bc0108005053609e40878139027a0b1c5b18ab312ce149c48c413d9402282c34c83390642291a09cc2cb0592273c4ff8e611231043e4b38011021e03b2097c2790711043e4b382671cc227844b38eff0021015e01d82e7072500ee4b3817700760bcc176856f07e619f4317812f069a0d8c1bb80910bb212741d487890806077c0eb8279051e0a440f08059145e00843488315021e04e43e3801104ce0ae456e883500ae28d201dc17712ce005401d813d0ade0fcc31782eb025e024411d849d06861e2420180bb04f201640a9413d82ee00ec00a82ef051e0614082813d131506160bb803b05de0a3c1bb8015030a008c00f870b255216b44c64185802a04420bbc63506f2)) (q (ReplayFast.packedGroup 6 0x175431f86410a6d01be2dc85db199a1584245405f804a014450185ef140e036450284cb192641f41df83df0892210403787db0eda0e8402f8a0e81b30f8c08089ff05aa283a068c0510596013a062c0df221101be31689ce80a32e1492a8b7f1416001402780c5156601440688b870a0203743aa8a6b103201bc8e6834d037a102c06c40dd821607e4265812502b503460628367156501460628ab306ce2e145bc8643018a2acc5bf8a0b03ea2e1c0288c29021607e430b906f02461862062cb8524aa25cc4b78b7f009e03440628b7901ba185c0968b871bbe181c5b1818116f904b60278b7f170a495406880c501ba185c5bc86430a06282c0fa82d502720994433862301eb14241b840dd96f2190c0688503141612fc21c881110861e940fa80f5026e188c5c383710236344c8f28b4f0296142409c40d194161d548d58a6a818b2dfc5c28503141612fc21c880d100a1fa43d884cb01a2185c6de8f1f0472420c649907d16c60a8c1678b75077e11243ed80c50886111c37a865d021103462658b85061a2dfa030c4bf190a192a028ca0b170e2e140288629009e282c2278a6b170e2de4037816c809f2bdc02780610a022bf2030c04f0a060d9c545404f809e2a2c030834d031d013e00889db224220443fa8061069a00140fa81470e46060c02788af01a22bd4353850915e2460437484bf018a17bc0d38c510c4618c41fe83bf1bd630049108449147603fc24640d18022276c890880d100a013c57387db08921a7c1c181f5028e1c8c57884bf109a03142f78c510b3e47d457983bf0691013e030834d000a04b414c403781a200dc09a80dd009d0186030800513b6051c14c812d15ce05241b38afd0d3218220a4c061000a0a640968ae70022276c54581690a0644b40518392825b09fc012406186c600444ed81f5028e23ec573837906ee2bf45458423197a20344078769106e0b1428285d500c239840968674828f006c0dc413d84ee20fa09ccb7d16f21f2c5b1413185f618bc39a41018c8612d417840f18202175c4e0800501e202d4517813d13620a7461189c709fe26e2078c9c5020226ec09889c7138202d44d883790c9620343d8800501e226fc4e1813913720aa49304139869e452c13c8298826302d44d889bb06aa03c44df8697138a28bc09e862909fa23144de85d702720082080c9c101e226fc1b789c7138602d449f81011372461415d89b5136e0e1c2f88967138a12fc098410186de271c07889bf0d2e02d44d8893f06da0d4c67f8100827b03c44df80b5136213e44e041019a3a2712078c9c1020203c42eb413b997a203c41b8769101a1ec4282869906a6330c3fb90c7059e03e4311836d05e903c64b3813b138e02d44d88cbd101e20dc0028101136a270c4e282bf01e226cc4dc836d05321acc965924d054205d416f88df041504ee353850920a2175c080c13b138e1a9c28490511376001408089c5138202d44d885030c96203c3b48c7f0f7635cc4dc413b938202d449f89b118fe149c4dc413994fa335209bc643096a44ba098c6450a9904b6320863f0f2501863d8872903261a6466190cb00c20d4c730845b218e182c10041278c8a0c742cd8864823b3d94419901482370154067411986e60a5a087c74d0f1e160203ec07d06da1d7a045c3f501160fac055408b87ea001404583eb033e180c0ea408b80aa095c1fa868b0022021c087808b05ed043e1fa8005030e015412b82110ef61cf41f5819f176a19ac33383df204d022e53f836d16b6380c59c405580d6043c1fa802f08fa015479d806b156e043a02ac06b021e0fd4017846508ee015400282eb01ee0164120807f011620cc79c408b80b20904035810f076e022c49d883303463cc2045c06b021e158c55b804500d6043c7988e9b04d22e64045835880fb01f4299410381660d4206dc1272455020e012808306de04a4281891e8183330c3fb82cf24e102fe0c8924c810701d405b82710452089c13e407d8dfa0972018cc750062093400d851f097e032a018cc75003606ec3168887037200140ae80f90a3e140c25f864b10221fd4034803115e608e42c781791846112408d848d069a188c499403198ea006c0dc862d110e06ec28f806915b219141c2864b10221fe44068011097e1c8c74781bf06062bd42248af106ca17bc1fe8941006101a61668010807f0574082810d124a31d431682430022006c0dc8887037600fc1bd85c3077e04b428f87090c96204440687f90fd207bc5e18ada807f0574002803f01f231d43af8243069a0de4008801b10ea06ec0dc88b50e3a1a6431481e700d100fe1b1875e804731d406580250d0e001400d807d02620824081835104f209fc0948023080600fc0dd86170a3e0b2c08c83790b3a076201fc06b00a9008e03e8083004a1a1c09882c103c60da406d835118ea040c094820904fe0f7c035823d124e4aa42bc805503c2032c002801b0376185c28f82cb059a008c395826711ee23ec56c8643031604746c382d302d2203401b83eb018a02fc0608117078e00fc66b4131892e0a0411b412f86aa004438e8505059a32f407081bb101e20dc19886c913be1a640c0826682530a242d782cb0592273a031c011151a018a08dc1b90a3e221c6dc88b4823321d473088b480ab015408740a1805218b4050410f819e0fdc08780cf1f76) (ReplayFast.packedGroup 6 0x1453d8a8102120db44b38d8101da0a6453f8a310172141403e8a5d0c8a3c74105862910ce21fc03f85952415012602e805301de012202ec09b00a50126029806100e234741c980bb0092014c03086b7018201c401283930c0a2c640518a990a0a32f44078769011e292c0ff8115234e0e940b1805c811f018402980250be601c2030c0530092018404d8b3280c334740298135011d014e0128049165a04641af8d1d011e001414c828706fa293c15d8d031636071418f80551a1a0492024c049011e018402980e080c302440248061149d0246024813300c20382047cb3d012202ba030c061015d017603581708093012416680e7052e048c01289f713e20304197805d0962133c26480f113de030c40887f90f4a18144f4831701c90176073829713e20304012808f00ba03c401284c10c0a00bc18b89e8811f27c4073829713ee00942d980050092272c1aa8505011e180c1c984311fe5039e07a80e713e103d602482cd01ea026c4fb40f58d6e03be1b180c081cf0b3402440e187223882024c04916862cec04dc005004a0de40cb8127013501260708a9f0092294435b80251676030403884c1054a2c7418b8a5f005d03860248a5101ce2c7418b80e11675039e59d81830d6e27cc01280c10c0a039a024c6b701ea012458e8653004a1adc59d80c117b603ba024c02505f2021c02486b701eb02bc59d40498b66133c0248c0704dd030608c879901ea02d4060892d1262377c54f40c18232169c07a8699025a0b3454c83530a0a32f4406880f0f621da441b80c10c46431a096c1190b4e03d429389ca815f04dc057411981ea04b463a811914aa04f409c8a4e827b29441d190af149e078c09d8a2882330e7c5278119027104b6096813d06de2cfa09ec13312ce04e609a8061015d04b66c08139025a2a7209cc0f50d3205a41a9896700e200ec59e412d92ce01c207ac0f5165204b409b8b24825b03d45948b25024f014c03040f592ce0512057c0711689026e14b809196720e7c030c09100c20dbc598406180c2024409a8a4b098a0d9c0178a9901fe03d2030c09100c200141b3836f165e2a6452581991b1a4a845b582d5101e028c591876902d2140c8d3409187222ce403083910bae0c941668367015e2a7a029c053026e0de40484053826e0d9c09a8725000a188c25f8053153e2cbc3258811108605bc58e814b164e049c0518b6a80a704dc311802506ce04d403081390a060b340298b2b0c8604b42bf4053826e12fc091802500a601c40028379010e132c87e80091e7e3fb41c080330b6e157a029c34d00a6024609b80050dd210c40028b6b026d014e0128087004a04d409b8091004a0d34174813d05a2014c04d835104da08bc1c0413d8272140c07c813d20ae2c8a09ec72502d222fc431413986ce025209bc13500e21e6209ac07106de04d463a8a54826b0094038836f000a4434590813d004901864fa807113ee12fc1b789ed06ce272c0f589f30e4600140128b6b06f2028c09389eb025627a432283190c9601844088595049242b40784127869e05a46ad4071824e27d409c89ed00e203c419284c51c1a02d44e54071824e009409a89cb017601c209ac12713ea04dc09a8139827231d407841398e3e02d44e58025026e00141ba84c5102214cc1b680ed04921d7c37e80b904ba27a209bc1eb03ee272c6c089ec824f02d4073c127154207d409b80e7000a009431485010272219c3228a97027b03b405c807c8273140431484bf101e20dc1c888d511b22a7c2cc85970c06072c62286950d261a641ab877681cf2a7c012878d031628a40738a9a826f28f454f4127824e07d409ac0251672141435b8005093613fc408814510860d8c150812b0e2609542eb80a9142e1914012866d025b16548564127804a0db41cd81c50a66001437d8c750a0a07d438f86b7093613fc408812d024e2922096c02506da0e6c0e285330dfa00143af80ed0172097437d8c7503ea19340968249024e2c5a096c02506da0e6c0e28533000a1bec594812781fa0d1c68682df0282049618d827682470904012410983ea07c40784101805e03d603181cc81bf0db43b7802481bb16cc00d40d986560cf2068c0ff0509031e1518cf8818b0d440ae4063802a03140028c7501da0db42168d8117320fcc52f836f073a0e6c06386fb038a071c0e4806309b20812031c4ed00c5031e1f98310818b297c1f9804f00d2009425880f9000a308c062810b02aa04a465889e113b2140c11840c5804a001461183f3009e01a4065802100b232c44f089d91a2e0d3c4a98367139101a6163806880df04f4112827480bf017c027844f059a22e202fc10b03f20c4c1fa84d080a3032c2628020809f006c0288919009d01460288005009e1ca402f813303e2346c6ec8811101a210c3d880cb0b360c9c165843f07320afc685867313f218a44f68a050de6283c1bc836705320aa44e7827913fe0424167908280bf032c01080d100de017a03cd0eb06f20a64066828105060b5c8a384dd018a154c1de81ec80df14042818a0f06ce273a02fc051140617bc25f8893112e013c2cd8729032a204440688130ff21fd442187e9100a20ec09382e113f2017c269806f140a190c336862301ea0102037c7e90bde132c649907d077e112422384410382031c2dc91c90fa61f8c417806f00f2))) (q (q (ReplayFast.packedGroup 6 0x4a41338169223a247a007c01300a20044003800f00460bb4179815d0c4612c41bb8c7506c60de40948267001a168c48f4013800a008c13b83e9002e004c12088331cfa159403287790efa1f4c844801f003a002200fc41b086239cc10f8e78803b0fa41b6828f1ca62fac20d84311ce6000c73c84f71779005e002801707ba007200bc01d07e6008c1f484e30482083c3c087cf0026025c3cd8e7d002e39fc00f82eb0541007e007801d07d2004c01185b101ba0bb471a84691cea184c5e24017802600741f480231c5611e473c8417007239ca009c0050026005c01982410046018c13b820f07d21e043a78833023a3ef41c583dd2001004e009801f0046003c177826d053200b400e83dd002e004c52f801f003a003c17780dd008e1d7c2b78019086200ac18482612302490a00fc2a10027008c00f826d0052089c1518277051e005c0238a5f06da004c019824122b21de43c5883301ba16c405980c508360f740648217048d00a600f828f002e0ddc1b6834d002603e402480a300660904419841b0f3a157c5548095058a0b0c6d68a08803f297c1bb836d002e008c13680150536007c11382ab050226b406281ff03b5007e14d836319f2004c21d84f306f20d8c1bb836d0051005e00782ed05e6008c52f815d003a15bc1ee80dd00322e6c1bc88bc801f008c00783e9003e005c6588c75000d007e007842d0726005c027800f07d20b3c011834d1962001c00880cb00d20c4c1b1837913ce2724133869919861ec4026891e802f003c009c3e90039003e0288017000e003c009803500460fcc0ae82e9000a03740568c23079203344994017801e004c01a802304da08a400b86150ade00146fc821a802f00d417b80350026008c136822700cd003e007801d000e004c01a802302ba47c431682e9009e08740948069069e01c43e2400f800a00d4009801d00c60bdc30a8061000e003c05a802300220a846119291002e007c11e8539099e2adc044841b0106066a007c2f704660014150829905060e040074061800e008c3c385d9056215cc5a4800f054100760118276802702d40128035004609dc00e86150026347492791868027008c00e827704da161c30a856f0436001401a8061047e0a2c009801f01fa0832030c023003a0ba413b83f302ba09b430a8060803b00d417b80eb004609dc136858700d608fc00e8005006a0a642d88057813a015c476406b806a0bdc011826d0456019e00280ac80c30c14116803500462454497805d01660a7c0ff8530806b0b9401a405381ba0f2201ac2e7006900f62b780dd221100d6030800502c2008c01a87810f9e00f40b3880b03a900f6030802302ba00f40288053000e0a3c1b1836d00ce46742eb4067a42a06aa029c053019e39dc09f8e3480c30014028883314be001c099801100460db4027845d059a38dc62b847480bb0c1c12e403d956e0144002803c80a3008c12c8257019d00f6028816105ba1e043a78023007a0fcc011827700ba00440038165026601da02ec023019e39fc73d807307b639c2028c02302ba014402980f1129a035c50984811d2901460b08023007a084c3c08759019e38ac73e8e351cfe014473b8669082e04fc089837f1ce5014e85c922480a3008c71a8e7f090e39e201dc66b0c06036a011c02300760544082814d000a04841b4403b8076001c0028a33106601fc0118063008a012c1fb83eb07be3704108877b0e7a044406a8b9b1ffa045c5da901280970014519806301ba012c4b385cb011a372c864826f022248248ec82eb026201740748299068e0142011c3eb00760fdc045862307ea01ac029808718ea008c00280110036009408d805f009e01e448f8129025e28b2029c03b07ee20cc04583f500a60f7c030806700da03b41b68533073610c420d82ed0dfa1bec0e284ef0c2a164a036c06b02361aec66a82cd1a35019e01d83f707ea20cc02983df1102018600290131df63ff408b835c80a700ec00383f5000a28cc1fb80850116012c4b38dcb21920f7c029817b00da46cc05f866309e600a2029c3f7011600ec003808506b601741fa80051466259c0ff862f219215dc03f883300c210c420d817300a501861c9829b06c607cc255828c80bb03cc116809f04f5014e1a0858d0cc24042028c1f3051900a60148e210f32025427f8144807701ac12b811a806f093c003c02500a200dc002805906da0a641ce876f019a0a0415686fd09ba001c033403780a2259c02981b9006e01441b68d8100c100de02e818300ea017401d8b0f0022023c5778037069a05a439480050122102c431409181fe014a01bc05d0306014403a836d00ba00ec0478aef02d20e0c00889e7161e1ca4488891300a6390c890912d0762203405280a7006e041a047c051230a009201dc0531c860014028805d0022006c01281b9230a00ec09d80fb15ae0db414c839d019a0a0437e8951054100ee012801b03724614574816910d60d4c01d4051816a013c02e8011003601a448f80511172251202ec36700b901865478255150d0176008805d13920b34030405d80ba0dbc029804f1eee0094038c2a904cd01861b7804e80bb014c547829d01fe01741b7887a80bb0a74323810080a728fc008802100ba289c02991851472042409d836f148901766c0802080a731d4012805301e20b14024405386de) (ReplayFast.packedGroup 5 0xfcc007400b80163604006896700150036008800d008a0fd4005800506da03dc87a853306de03b403f875f0dfa1bec1348027173608140168189016d0046005800506da00341fa808b18ea0bb41b7896705320d6c02180590d0a016c03e8575122e0242006c277001631d418880068017005c006800b0022018c00a80370d1e0c4402580068023005c01b800500220a64005800d06221d7c17b82ed0aee001c31792a3028201fc4cf80ab05b60292008c00d002e00dc1bb836300160a740028055062215dc00392a307ea1a2c317801100920a3c01184310025008e0118061007216ec01d4049945e001414d82790156020c04a809d01a202ca005c0170622002c003401b810602aa00bc00d099e1a2c00b801b05d603da00dc2770035005e071800d800a01b4006805d00c600540248037004a020c03a8a33064a0c7c0538277010e0bac1748b99045a0a640a082a1210603a40958077013e031c29d8073002e0c2c885405d80da00340248037004a001413b83f5010a020c03a831f010e017c0308067244e0ddc058805d05d9019e04180ff0129017e09f866b0045012600690ad00490036036800500be018c00a800d004202240248a3319aa1aec166807307be044406a84b680bf01b4002800d0042022402486bb07ea02b403983eb027e0c04335847f00cd0086003804f06420082006c06d000a42b4027805f019601a41ca8129064606ec4f180790176003404089d909fe2782036c00500a900de137803680ab046c02a804700da104c13b81dc8027023c23f847b0025015e1518056809301bc02440bb871e012203cc079009102e606c8048804b0a8c01240ab83e60122007c00f015502d6069804880f701ec02440b385460512054c2a3015102be0668048815b003c2f540a7801e0ad204ac2a301290296151828c813f0a8c5cf409d85461e6204dc2a3142d025e4d680488123003c157408f801e1e42046c00f0a3502267018048810f0a8c38940838546175a03bc2a3236901d61518b3880e7003c6974071801e3caa036c00f1e6d01ae0078f3480cf003c7a64065801e3ca2030c00f1d8501460078f48809b003c7984047801e3ce201cc00f1d7100d60078e448067003c790402d801e3d82015c00f1ecd00a60078f3a8047003c763401f801e3d9200ec00f1e5d005e0078f588027003c7a54009801e00240a18f3e8023003c7b28f4f08fe3b22007c00500260144003800f0216018c00a8011003606e40128023002e028c059838d009e04a448f8c2304ce12fc281834f14c5005e011800f00c6004c02880070216005407c8011003606e401282a105360d3413f8281071a)) (q (ReplayFast.packedGroup 4 0x262001c00b00020fcc0028299001a03741f48071000600bc2b78551000e09b4007801514662e64232804c801f0bb404686150035000e038893d00050036000800b01ba00144388105021a0a643af8063018a047c49285f5001a16c413680970456026c02b801905dd00360298025012616d4057893280070194023802905de0bdc35f8483074e01ac2dc801d08e209140264001801a018c1728001001e00441369113007d00061bc836306ee002c06e8a2f0026008400b828f00020e5c08781b70a4e000a000c017051e028c0058013004216c400682e506c60ddc031834d01ba02e4841838701060254059809f02d200d401982a70001005e009837906c60ddc00580dd000a0a6c13c8017072e043c0db8e610899005e002800b002600842d88241001a0b9403180dd07d202e4841809f03f5004e00682eb00c6002c1f48071005200bc241806b123a10c405e40118016003417582e506f2018c06e800f0022004c00b80a9013600aa00bc00d002a01ec081401380160374006806306f20b94175800f002204141b18377002a03e4002829b04f2025c04a80b3013a02841424011809e00c4020806921060cb4015400f801a0bac1bc80150016037401480a9008201ec08180bc801b002c06e83e906f200341f9856f24860242006c00b07d2) (q (ReplayFast.packedGroup 2 0x41fb800a800300140008299001a002c06e83e907261d7c1f98003002215bc2a88007001e0054519801300ea020c04a8009063e021c0958345016601dc04f83530b6e00d400f8d2100a1004e13680b50415003e006800b01ba00442b78551000e09b400083f3000a003c14c401180020bbc17b8393001a) (ReplayFast.packedGroup 1 0x2c1fb80070002000c1b7800506da03b41058298800f00040058003007a037a001c00106da31d46c081748003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29844 : (runProg 6 (evenMask 217) (s29844,get4 s29844 0) p29844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h82 h86 h88 h90 h92 h100 h102 h104
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,Z7739,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4846 u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,(R Z6034 u82 82),Z1886,Z1886⟩,⟨Z2860,Z6683,Z2860,Z2860⟩⟩,⟨⟨Z181,(R Z3982 u72 72),Z181,Z181⟩,⟨(R u86 Z1052 86),(R Z5055 u120 120),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u42 Z2152 42),Z6159,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3111,Z6870,Z3111,Z3111⟩⟩,⟨⟨(R Z480 u26 26),Z4232,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1364,(R Z5299 u112 112),Z1364,Z1364⟩,⟨(R u42 Z2360 42),(R Z6302 u92 92),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3251 127),Z7135,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4634 u103 103) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5748 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z6550,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3495,Z7389,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3773,Z7767,(R u65 Z27 65)⟩,⟨Z940,(R (R Z4900 u72 72) u112 112),Z940,Z940⟩,⟨(R u102 Z1957 102),Z6067,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2961,Z6708,Z2961,Z2961⟩⟩,⟨⟨Z244,(R Z4032 u72 72),Z244,Z244⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5100,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2217,(R Z6194 u82 82),Z2217,Z2217⟩,⟨Z3149,(R Z6972 u92 92),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z543 79),Z4328,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1411,Z5442,Z1411,Z1411⟩,⟨(R Z2476 u40 40),Z6418,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3268 63),(R Z7197 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z714,(R (R Z4710 u112 112) u120 120),Z714,Z714⟩,⟨(R Z1656 u88 88),(R Z5864 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2671 u36 36),Z6571,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3561,Z7596,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7843,(R u1 Z45 1)⟩,⟨Z970,(R Z4934 u120 120),Z970,Z970⟩,⟨(R Z1998 u40 40),Z6094,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z3023 63),(R Z6753 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4092 u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1190 24),(R Z5188 u112 112),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u42 Z2255 42),(R Z6220 u82 82),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3196,(R Z7047 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z582,Z4428,Z582,Z582⟩,⟨Z1490,(R Z5506 u120 120),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R Z6460 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z7244 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4747 u72 72) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1782,Z5978,Z1782,Z1782⟩,⟨(R u113 Z2727 113),Z6610,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,(R Z7655 u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z986,Z4990,Z986,Z986⟩,⟨Z2135,Z6132,Z2135,Z2135⟩,⟨Z3075,(R Z6826 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1268 90),(R Z5244 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2318,Z6258,Z2318,Z2318⟩,⟨Z3224,(R Z7112 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R Z617 u92 92),Z4508,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1530,(R Z5659 u112 112),Z1530,Z1530⟩,⟨(R u49 Z2546 49),Z6513,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z7283 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4780 u72 72) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1852 100),Z6010,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6659,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3663,Z7709,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7755,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4855 u72 72) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),Z6039,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),Z6690,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z188 u72 72),(R Z3992 u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u86 Z1059 86),Z5061,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2156 42),Z6164,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3120 u92 92),Z6876,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z496,(R Z4242 u120 120),Z496,Z496⟩,⟨Z1387,(R Z5304 u120 120),Z1387,Z1387⟩,⟨(R u102 Z2382 102),Z6314,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3255 127),Z7159,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,(R Z4648 u103 103),Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5752,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),Z6555,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,Z7422,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,Z7793,(R u65 Z32 65)⟩,⟨Z950,Z4906,Z950,Z950⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6078,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u42 Z2977 42),Z6720,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4040 u72 72) u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1155,Z5127,Z1155,Z1155⟩,⟨Z2237,(R Z6199 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3154 127),Z6988,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4354 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1415 u26 26),Z5452,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2509 49),Z6434,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3272 63),(R (R Z7227 u82 82) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z719,(R Z4724 u120 120),Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5871 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2682,Z6583,Z2682,Z2682⟩,⟨Z3579,(R Z7633 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,Z7850,(R u65 Z70 65)⟩,⟨Z974,Z4954,Z974,Z974⟩,⟨Z2083,(R Z6102 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3036 63),(R Z6761 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4108 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1200 24),Z5209,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u100 Z2276 100),(R Z6227 u82 82),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3200,(R Z7051 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z590,(R Z4456 u112 112),Z590,Z590⟩,⟨Z1497,Z5596,Z1497,Z1497⟩,⟨(R u113 Z2533 113),(R Z6474 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3351,(R Z7252 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R Z4751 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),Z5987,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),Z6615,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R Z7679 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,(R Z3894 u72 72),Z139,Z139⟩,⟨Z990,(R Z5008 u112 112),Z990,Z990⟩,⟨(R u42 Z2140 42),Z6138,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3087,Z6834,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z437 65),(R Z4176 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1324 90),(R Z5254 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2342,Z6270,Z2342,Z2342⟩,⟨Z3228,(R Z7116 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z621 15),Z4536,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1534 86),(R Z5694 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2550 49),Z6527,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R Z7287 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z761 15),(R Z4800 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6016,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6664,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3680,Z7723,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7759,(R u1 Z18 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z4879 u72 72) u103 103) u112 112),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1906 102),(R Z6054 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2943 113),Z6695,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4004 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1111 86),(R Z5070 u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2189,(R Z6172 u82 82),Z2189,Z2189⟩,⟨Z3124,(R Z6889 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R Z507 u106 106),Z4249,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R Z1392 u92 92),(R Z5310 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6334,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),Z7165,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,(R Z4682 u120 120),Z694,Z694⟩,⟨Z1606,(R (R (R Z5832 u103 103) u112 112) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6560,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,Z7452,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3811,Z7817,(R u1 Z37 1)⟩,⟨Z960,(R Z4918 u120 120),Z960,Z960⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6083,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u90 Z2998 90),(R Z6736 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u86 Z281 86),Z4052,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1176 u88 88),(R Z5144 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2242,(R Z6204 u82 82),Z2242,Z2242⟩,⟨(R u127 Z3165 127),Z6996,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z562,(R Z4359 u120 120),Z562,Z562⟩,⟨Z1452,Z5462,Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6442,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),(R (R Z7232 u82 82) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z723,(R Z4733 u72 72),Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5955,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2689 100),Z6588,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3589,(R Z7642 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R Z4963 u120 120),Z978,Z978⟩,⟨Z2109,Z6108,Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z6778,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z354,Z4120,Z354,Z354⟩,⟨(R Z1256 u26 26),(R Z5219 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6232 u82 82),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3209,Z7067,Z3209,Z3209⟩⟩,⟨⟨Z602,Z4468,Z602,Z602⟩,⟨Z1504,Z5606,Z1504,Z1504⟩,⟨(R u113 Z2538 113),(R Z6486 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,(R Z7256 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4764 u72 72) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1817 u103 103),Z5994,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2750,Z6622,Z2750,Z2750⟩,⟨Z3641,(R Z7684 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3926,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5032 u103 103) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u42 Z2144 42),Z6147,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3095,Z6839,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5260 u103 103),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2347,Z6278,Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z7122,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4542 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u86 Z1540 86),Z5707,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2570 113),Z6536,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3462,(R Z7291 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4809 u72 72) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1860 100),Z6023,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2815 63),Z6670,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3701,Z7727,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,Z7763,(R u65 Z22 65)⟩,⟨Z917,(R (R Z4894 u72 72) u112 112),Z917,Z917⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6062,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2953 113),Z6702,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4008 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5091,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2204,(R (R Z6186 u82 82) u92 92),Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z6900,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4320,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1401,Z5432,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6402 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R (R Z7176 u82 82) u92 92),Z3264,Z3264⟩⟩,⟨⟨Z702,(R Z4696 u112 112),Z702,Z702⟩,⟨Z1629,(R (R Z5857 u112 112) u120 120),Z1629,Z1629⟩,⟨Z2658,Z6566,Z2658,Z2658⟩,⟨Z3555,(R Z7572 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,Z7837,(R u1 Z41 1)⟩,⟨Z965,Z4925,Z965,Z965⟩,⟨(R u102 Z1969 102),Z6088,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u90 Z3009 90),Z6743,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4072,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1181,(R (R Z5168 u103 103) u112 112),Z1181,Z1181⟩,⟨Z2248,(R Z6215 u82 82),Z2248,Z2248⟩,⟨Z3182,(R Z7038 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z573,Z4366,Z573,Z573⟩,⟨Z1469,Z5497,Z1469,Z1469⟩,⟨(R u113 Z2525 113),(R Z6454 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R (R Z7236 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),(R Z4739 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5962 u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),Z6596,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3604,(R Z7648 u92 92),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z982 24),Z4980,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2130 u106 106),(R Z6124 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6821 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4131,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1262 90),Z5236,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2304,(R Z6248 u92 92),Z2304,Z2304⟩,⟨Z3216,Z7106,Z3216,Z3216⟩⟩,⟨⟨Z613,Z4496,Z613,Z613⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5648 u112 112),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2542 49),Z6494,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R Z7278 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),(R Z4772 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1848 100),Z5999,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6628,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3647,Z7693,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z3962 u120 120),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1023,(R Z5047 u112 112),Z1023,Z1023⟩,⟨(R u42 Z2148 42),Z6152,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3100,Z6844,Z3100,Z3100⟩⟩,⟨⟨Z459,Z4210,Z459,Z459⟩,⟨Z1341,(R Z5265 u120 120),Z1341,Z1341⟩,⟨Z2352,Z6286,Z2352,Z2352⟩,⟨(R u63 Z3247 63),Z7131,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4548,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5740 u120 120),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2594,Z6546,Z2594,Z2594⟩,⟨Z3488,Z7357,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z785 79),(R Z4827 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1864 100),Z6028,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u63 Z2826 63),Z6676,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,Z7733,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,Z7743,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4851 u72 72) u103 103),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1887,(R Z6035 u82 82),Z1887,Z1887⟩,⟨(R u24 Z2872 24),Z6684,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u100 Z182 100),(R Z3983 u72 72),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u86 Z1053 86),Z5056,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u42 Z2153 42),Z6160,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3114,Z6871,Z3114,Z3114⟩⟩,⟨⟨Z486,Z4236,Z486,Z486⟩,⟨Z1366,(R Z5300 u120 120),Z1366,Z1366⟩,⟨(R u42 Z2361 42),Z6310,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3252 127),Z7136,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,(R (R Z4636 u103 103) u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5749 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z6551,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3496,Z7391,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,Z7768,(R u65 Z28 65)⟩,⟨Z941,(R (R Z4901 u72 72) u120 120),Z941,Z941⟩,⟨(R u102 Z1958 102),Z6068,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2965,Z6711,Z2965,Z2965⟩⟩,⟨⟨Z247,(R (R Z4034 u72 72) u112 112),Z247,Z247⟩,⟨Z1129,Z5115,Z1129,Z1129⟩,⟨Z2218,(R Z6195 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3151 127),(R Z6977 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4340 u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1412,Z5443,Z1412,Z1412⟩,⟨Z2477,Z6426,Z2477,Z2477⟩,⟨(R u63 Z3269 63),(R Z7198 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z715,(R (R Z4712 u112 112) u120 120),Z715,Z715⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5865 u112 112),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2672 u36 36),Z6572,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3572,Z7619,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,Z7845,(R u65 Z62 65)⟩,⟨(R u24 Z971 24),Z4935,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1999 u40 40),Z6095,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3024 63),(R Z6754 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4098,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1191 24),(R Z5189 u112 112),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u42 Z2258 42),(R Z6222 u82 82),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3197,(R Z7048 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z585,(R Z4440 u103 103),Z585,Z585⟩,⟨Z1494,(R Z5507 u120 120),Z1494,Z1494⟩,⟨(R u113 Z2530 113),(R Z6464 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z7245 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4748 u72 72) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),Z5980,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),Z6611,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3618,(R Z7673 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z987 24),Z4991,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u42 Z2137 42),Z6134,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3080,(R Z6827 u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z423 1),(R Z4160 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1287,Z5245,Z1287,Z1287⟩,⟨Z2326,Z6260,Z2326,Z2326⟩,⟨Z3225,(R Z7113 u92 92),Z3225,Z3225⟩⟩,⟨⟨Z618,Z4512,Z618,Z618⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5660 u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2547 49),Z6514,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z7284 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z758,(R (R Z4781 u72 72) u120 120),Z758,Z758⟩,⟨(R u100 Z1853 100),Z6011,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u102 Z2796 102),Z6660,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3665,Z7718,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3756,Z7756,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4856 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),Z6040,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),Z6691,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z194,(R Z3998 u72 72),Z194,Z194⟩,⟨Z1063,Z5062,Z1063,Z1063⟩,⟨(R u42 Z2157 42),Z6166,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z3121 u92 92),Z6877,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4243 u120 120),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1388 u92 92),(R (R Z5307 u112 112) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2383 102),Z6318,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3256 127),Z7162,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,Z4676,Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5823 u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6556,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z7430 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7796,(R u65 Z34 65)⟩,⟨Z951,Z4908,Z951,Z951⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6079,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u42 Z2979 42),Z6721,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4044 u72 72),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1167,(R Z5134 u112 112),Z1167,Z1167⟩,⟨Z2238,(R Z6200 u82 82),Z2238,Z2238⟩,⟨(R u127 Z3162 127),Z6989,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4356 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1416 u26 26),Z5458,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2510 49),Z6435,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),(R (R Z7228 u82 82) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z720,(R Z4726 u120 120),Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5872 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2683 100),Z6584,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3581,(R Z7638 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3866,Z7852,(R Z87 u82 82)⟩,⟨(R u24 Z975 24),Z4955,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u42 Z2084 42),(R Z6103 u82 82),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3037 63),(R Z6763 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4110 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),Z5210,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u100 Z2277 100),(R Z6228 u82 82),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3201,(R Z7052 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z591,(R Z4458 u120 120),Z591,Z591⟩,⟨Z1499,Z5597,Z1499,Z1499⟩,⟨(R u113 Z2534 113),(R Z6476 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3352,(R Z7253 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),(R Z4753 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,Z5990,Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z6616,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R Z7680 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,⟨Z1006,(R Z5009 u120 120),Z1006,Z1006⟩,⟨(R u42 Z2141 42),Z6139,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3091,Z6835,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),(R Z4178 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1333 90),(R Z5255 u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2343,Z6272,Z2343,Z2343⟩,⟨Z3229,(R Z7117 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z622 15),(R Z4538 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1535 86),(R Z5699 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2551 49),Z6530,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R Z7288 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z762 15),(R Z4801 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6018,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2806,Z6666,Z2806,Z2806⟩,⟨Z3684,Z7724,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z7760,(R u65 Z19 65)⟩,⟨(R Z887 u22 22),(R (R Z4890 u72 72) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1923 u103 103),(R Z6055 u92 92),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2946 113),Z6696,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4005 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1112 86),Z5071,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2191,(R Z6174 u82 82),Z2191,Z2191⟩,⟨(R u63 Z3125 63),Z6890,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,Z4251,Z512,Z512⟩,⟨Z1393,(R Z5311 u120 120),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6336,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z7166,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R Z4684 u120 120),Z695,Z695⟩,⟨(R u24 Z1617 24),(R (R Z5833 u103 103) u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2645,Z6562,Z2645,Z2645⟩,⟨Z3525,Z7478,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,Z7833,(R u1 Z38 1)⟩,⟨Z961,Z4919,Z961,Z961⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6084,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3002,Z6737,Z3002,Z3002⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4056,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1177 u88 88),(R Z5145 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2243 42),(R Z6210 u82 82),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3166 127),Z6998,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z565,(R Z4360 u120 120),Z565,Z565⟩,⟨Z1454,Z5463,Z1454,Z1454⟩,⟨(R u49 Z2515 49),Z6444,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3297 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4734 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5956,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2693 100),Z6590,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3591,(R Z7643 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z4964,Z979,Z979⟩,⟨Z2121,Z6110,Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z6783,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4124,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1257 u26 26),Z5220,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2295,Z6234,Z2295,Z2295⟩,⟨Z3210,Z7081,Z3210,Z3210⟩⟩,⟨⟨Z604,Z4472,Z604,Z604⟩,⟨Z1510,Z5607,Z1510,Z1510⟩,⟨(R u113 Z2539 113),(R Z6488 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3372,(R Z7260 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4765 u72 72) u120 120),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5995,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2753,Z6623,Z2753,Z2753⟩,⟨Z3642,Z7688,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3930,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z5043 u112 112),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u42 Z2145 42),Z6148,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3096,Z6840,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),Z4196,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5262,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z7123,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4543 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1541 86),(R (R Z5728 u103 103) u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2572 113),Z6538,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,(R Z7292 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4810 u72 72) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6024,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z2820 63),Z6672,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3708,Z7728,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,Z7764,(R u65 Z23 65)⟩,⟨Z922,(R Z4897 u72 72),Z922,Z922⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6063,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2955 113),Z6703,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4020 u72 72) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5096,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2210,(R (R Z6188 u82 82) u92 92),Z2210,Z2210⟩,⟨(R u63 Z3136 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4322,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1402,(R Z5439 u112 112),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6404 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7183 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,(R Z4698 u120 120),Z704,Z704⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5858 u112 112),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2665,Z6567,Z2665,Z2665⟩,⟨Z3557,Z7578,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7839,(R u1 Z42 1)⟩,⟨Z966,Z4926,Z966,Z966⟩,⟨(R u102 Z1975 102),Z6090,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z3012 u106 106),Z6747,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4076,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u24 Z1187 24),(R Z5179 u112 112),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2249,(R Z6216 u82 82),Z2249,Z2249⟩,⟨Z3186,(R (R Z7041 u82 82) u92 92),Z3186,Z3186⟩⟩,⟨⟨Z579,Z4368,Z579,Z579⟩,⟨Z1470,(R (R Z5503 u112 112) u120 120),Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R Z6455 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R (R Z7237 u82 82) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z734 15),(R Z4740 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5964 u82 82),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2707 49),Z6599,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R Z7649 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z983 24),(R Z4987 u112 112),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z2131 u106 106),Z6127,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6823 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,⟨(R u90 Z1264 90),(R Z5239 u103 103),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2313,Z6250,Z2313,Z2313⟩,⟨Z3220,(R Z7107 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R Z614 u92 92),(R Z4500 u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5650 u120 120),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2543 49),Z6495,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R Z7279 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),(R Z4773 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6000,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6654,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3649,Z7694,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z175,(R Z3976 u72 72),Z175,Z175⟩,⟨(R Z1046 u22 22),(R (R Z5051 u112 112) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2149 42),Z6155,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3105,Z6845,Z3105,Z3105⟩⟩,⟨⟨Z460,Z4211,Z460,Z460⟩,⟨Z1343,Z5266,Z1343,Z1343⟩,⟨(R u42 Z2354 42),Z6290,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3248 127),Z7132,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4552,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1545 90),Z5741,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2597 49),Z6547,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,Z7361,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4835 u72 72) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1868 100),Z6030,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z2847 127),Z6678,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3722,Z7735,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7744,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4853 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),(R Z6036 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2880 u40 40),Z6686,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u100 Z183 100),(R Z3984 u72 72),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u86 Z1057 86),Z5058,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2154 42),Z6162,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3118,Z6873,Z3118,Z3118⟩⟩,⟨⟨(R u90 Z488 90),(R Z4240 u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨Z2364,Z6311,Z2364,Z2364⟩,⟨(R u127 Z3253 127),Z7151,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,(R (R Z4638 u103 103) u120 120),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5750 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z6552,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3498,Z7413,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,Z7783,(R u65 Z30 65)⟩,⟨Z948,(R (R Z4902 u72 72) u120 120),Z948,Z948⟩,⟨(R u102 Z1959 102),Z6070,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u42 Z2968 42),Z6713,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z249,(R (R Z4036 u72 72) u112 112),Z249,Z249⟩,⟨(R u24 Z1130 24),Z5116,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2230,(R Z6196 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R Z6978 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4348,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1413,(R Z5450 u112 112),Z1413,Z1413⟩,⟨(R Z2478 u40 40),Z6430,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R (R Z7215 u82 82) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z716,(R Z4716 u112 112),Z716,Z716⟩,⟨Z1659,(R (R Z5869 u112 112) u120 120),Z1659,Z1659⟩,⟨(R Z2673 u36 36),Z6579,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3575,Z7622,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7847,(R u65 Z63 65)⟩,⟨Z972,Z4936,Z972,Z972⟩,⟨(R Z2001 u40 40),Z6098,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3025 63),(R Z6759 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4100,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),(R Z5191 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2261,(R Z6224 u82 82),Z2261,Z2261⟩,⟨Z3198,(R Z7049 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z587,Z4448,Z587,Z587⟩,⟨Z1495,Z5508,Z1495,Z1495⟩,⟨(R u113 Z2531 113),(R Z6470 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z7247 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R Z4749 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R Z5982 u92 92),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2733 113),Z6612,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3619,(R Z7674 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z988 24),Z5000,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u42 Z2138 42),Z6135,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3085,Z6829,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),Z4168,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1320 90),Z5246,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2328,Z6262,Z2328,Z2328⟩,⟨Z3226,(R Z7114 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z619 15),(R Z4524 u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1532 90),Z5661,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2548 49),Z6519,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R Z7285 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z759 15),(R Z4782 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1854 100),Z6012,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u86 Z2797 86),Z6662,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3668,Z7719,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,Z7757,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4857 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,Z6042,Z1897,Z1897⟩,⟨(R u49 Z2932 49),Z6692,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4000 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1075,Z5068,Z1075,Z1075⟩,⟨(R u42 Z2159 42),Z6168,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z3122 u92 92),Z6878,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4244 u120 120),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1389 u92 92),(R Z5308 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2384,Z6326,Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z7163,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R Z4680 u112 112),Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5824 u103 103) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6558,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,Z7445,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7804,Z35⟩,⟨Z952,Z4910,Z952,Z952⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6080,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2992,Z6726,Z2992,Z2992⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4046 u72 72),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1168,(R Z5135 u120 120),Z1168,Z1168⟩,⟨Z2240,(R Z6202 u82 82),Z2240,Z2240⟩,⟨(R u127 Z3163 127),Z6992,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4357 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1420 u26 26),(R Z5460 u112 112),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2511 49),Z6436,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),(R (R Z7229 u82 82) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z721,(R Z4728 u120 120),Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5915,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2687 100),Z6586,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3582,(R Z7639 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u24 Z976 24),Z4960,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u42 Z2086 42),(R Z6104 u82 82),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3045 127),(R Z6767 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4112 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1202 24),Z5211,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2278,(R Z6230 u82 82),Z2278,Z2278⟩,⟨Z3203,Z7058,Z3203,Z3203⟩⟩,⟨⟨Z593,(R Z4460 u120 120),Z593,Z593⟩,⟨Z1500,(R Z5604 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2535 113),(R Z6479 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3353,(R Z7254 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),(R Z4756 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1799 100),Z5991,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),Z6618,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,(R Z7681 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z146,Z3914,Z146,Z146⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5010,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u42 Z2142 42),Z6140,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3092,Z6836,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),(R Z4180 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5256,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2344,Z6274,Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z7118,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4540 u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5704 u112 112),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2568 113),Z6534,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,(R Z7289 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z763 15),(R Z4802 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1858 100),Z6019,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u63 Z2811 63),Z6668,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3686,Z7725,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7761,(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R (R Z4891 u72 72) u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6056 u92 92),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2947 113),Z6698,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4006 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1122 86),Z5072,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2197,(R Z6182 u82 82),Z2197,Z2197⟩,⟨(R u63 Z3126 63),Z6891,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4252,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1399,Z5312,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6338,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z7171,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z696,Z4688,Z696,Z696⟩,⟨(R u24 Z1623 24),(R (R Z5834 u103 103) u112 112),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2647,Z6563,Z2647,Z2647⟩,⟨Z3536,Z7485,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,Z7834,(R u1 Z39 1)⟩,⟨Z962,Z4922,Z962,Z962⟩,⟨(R u102 Z1967 102),Z6086,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u90 Z3004 90),Z6738,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u86 Z290 86),Z4062,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1179 u88 88),Z5146,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2245 42),(R Z6212 u82 82),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3175,Z6999,Z3175,Z3175⟩⟩,⟨⟨Z567,Z4362,Z567,Z567⟩,⟨Z1456,(R Z5495 u112 112),Z1456,Z1456⟩,⟨(R u49 Z2518 49),Z6448,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7234 u82 82) u92 92),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4736 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5958,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2695 u120 120),Z6591,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3595,(R Z7646 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,Z4965,Z980,Z980⟩,⟨Z2122,Z6118,Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R Z6818 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u24 Z359 24),Z4129,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1259 u26 26),Z5221,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,Z6242,Z2300,Z2300⟩,⟨Z3214,Z7097,Z3214,Z3214⟩⟩,⟨⟨Z606,(R Z4484 u103 103),Z606,Z606⟩,⟨Z1516,(R (R Z5628 u103 103) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2540 113),(R Z6490 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3373,(R Z7264 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z750 79),(R Z4769 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1846 100),Z5996,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2764,Z6626,Z2764,Z2764⟩,⟨Z3644,Z7691,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3954,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5044 u120 120),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u42 Z2146 42),Z6150,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3097,Z6842,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z450 65),Z4208,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5263,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u42 Z2349 42),Z6282,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3238 63),Z7125,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4544 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1542,(R (R Z5729 u103 103) u120 120),Z1542,Z1542⟩,⟨(R u113 Z2575 113),Z6539,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,(R Z7340 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z767 15),(R Z4811 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6026,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z2823 63),Z6674,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3710,Z7729,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,Z7765,(R u65 Z24 65)⟩,⟨Z938,(R (R (R Z4898 u72 72) u112 112) u120 120),Z938,Z938⟩,⟨(R u102 Z1955 102),Z6064,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2956 113),Z6706,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4028 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5098 u112 112),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2212,(R Z6190 u82 82),Z2212,Z2212⟩,⟨(R u63 Z3138 63),(R Z6906 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4324,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R Z5440 u120 120),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6410,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7185 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z708,(R Z4700 u120 120),Z708,Z708⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5859 u112 112),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2669,Z6568,Z2669,Z2669⟩,⟨Z3559,Z7582,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,Z7840,(R u1 Z43 1)⟩,⟨Z967,Z4931,Z967,Z967⟩,⟨Z1989,Z6091,Z1989,Z1989⟩,⟨Z3018,(R Z6748 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,⟨(R u24 Z1188 24),(R Z5183 u112 112),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2252,(R Z6218 u82 82),Z2252,Z2252⟩,⟨Z3194,(R Z7042 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z580,Z4424,Z580,Z580⟩,⟨Z1471,(R Z5504 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2527 113),(R Z6456 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7238 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),(R Z4745 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1754 100),Z5966,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2717 49),Z6600,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3614,(R Z7650 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z984,(R Z4988 u120 120),Z984,Z984⟩,⟨(R Z2133 u106 106),Z6130,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6824 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1265 90),Z5241,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2315,Z6254,Z2315,Z2315⟩,⟨Z3221,(R Z7108 u92 92),Z3221,Z3221⟩⟩,⟨⟨(R Z615 u92 92),(R Z4502 u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u90 Z1527 90),Z5652,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2544 49),Z6503,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R Z7281 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z754 79),(R Z4778 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6006,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u102 Z2787 102),Z6656,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3651,Z7696,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z3978 u72 72),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1048 u22 22),(R Z5052 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2150 42),Z6156,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3108,Z6846,Z3108,Z3108⟩⟩,⟨⟨(R u42 Z466 42),Z4212,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1344,Z5267,Z1344,Z1344⟩,⟨(R u42 Z2355 42),Z6292,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3249 127),Z7133,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4628 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1546 86),(R Z5744 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2598 49),Z6548,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,Z7369,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z790 79),(R Z4836 u72 72),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1871,Z6031,Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6680,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3724,Z7736,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7754,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4854 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),Z6038,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2912,Z6688,Z2912,Z2912⟩⟩,⟨⟨(R u100 Z187 100),(R Z3990 u72 72),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u86 Z1058 86),Z5060,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2155 42),Z6163,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3119 u92 92),Z6875,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4241 u120 120),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1382,(R Z5303 u112 112),Z1382,Z1382⟩,⟨(R u42 Z2367 42),Z6312,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3254 127),Z7158,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R (R Z4640 u103 103) u120 120),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5751 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z6554,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3500,Z7417,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,Z7790,(R u65 Z31 65)⟩,⟨Z949,Z4904,Z949,Z949⟩,⟨(R u102 Z1960 102),Z6071,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2976,(R Z6719 u92 92),Z2976,Z2976⟩⟩,⟨⟨Z258,(R (R Z4038 u72 72) u120 120),Z258,Z258⟩,⟨(R u24 Z1132 24),Z5125,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2236,(R Z6198 u82 82),Z2236,Z2236⟩,⟨(R u127 Z3153 127),Z6982,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4352,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1414,(R Z5451 u120 120),Z1414,Z1414⟩,⟨(R Z2479 u40 40),Z6432,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3271 63),(R Z7222 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z718,(R Z4720 u112 112),Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5870 u112 112) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2681 100),Z6580,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3578,Z7629,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7848,(R u65 Z66 65)⟩,⟨Z973,Z4953,Z973,Z973⟩,⟨(R Z2002 u40 40),Z6099,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3031 63),(R Z6760 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4104,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1199 24),Z5192,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2267 u36 36),(R Z6226 u82 82),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3199,(R Z7050 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z588,Z4452,Z588,Z588⟩,⟨Z1496,Z5587,Z1496,Z1496⟩,⟨(R u113 Z2532 113),(R Z6472 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R Z7251 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R Z4750 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R Z5984 u92 92),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),Z6614,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R Z7677 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z989 24),Z5006,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u42 Z2139 42),Z6136,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3086,Z6831,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),Z4172,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1321 90),Z5247,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2339,Z6264,Z2339,Z2339⟩,⟨Z3227,(R Z7115 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z620 15),Z4532,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u90 Z1533 90),(R (R Z5683 u103 103) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2549 49),Z6522,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,(R Z7286 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),(R Z4783 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6015,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6663,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3670,Z7722,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,Z7758,(R u1 Z12 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4858 u72 72),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1905 102),Z6050,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2940 113),Z6694,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4002 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1110 86),(R Z5069 u112 112),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u42 Z2162 42),(R Z6170 u82 82),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R Z3123 u92 92),Z6880,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u90 Z502 90),Z4248,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1390 u92 92),(R Z5309 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2394 102),Z6330,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3258 127),Z7164,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R Z4681 u120 120),Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5828 u103 103) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6559,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,Z7448,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,Z7814,(R u1 Z36 1)⟩,⟨Z953,(R Z4917 u112 112),Z953,Z953⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6082,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u90 Z2995 90),(R Z6731 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4048 u72 72),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1171,Z5136,Z1171,Z1171⟩,⟨Z2241,(R Z6203 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6995,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4358 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R Z5461 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2512 49),Z6438,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3291 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z722,Z4732,Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5954,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2688,Z6587,Z2688,Z2688⟩,⟨Z3585,(R Z7640 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3869,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z977 24),(R Z4962 u112 112),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u42 Z2089 42),Z6106,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3049 127),Z6776,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4116,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1235,(R Z5218 u112 112),Z1235,Z1235⟩,⟨(R u100 Z2288 100),(R Z6231 u82 82),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3208,Z7062,Z3208,Z3208⟩⟩,⟨⟨Z595,Z4464,Z595,Z595⟩,⟨Z1503,(R Z5605 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2537 113),(R Z6482 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,(R Z7255 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R Z4757 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1800 100),Z5992,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),Z6619,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,(R Z7682 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z158,Z3922,Z158,Z158⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5011,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u42 Z2143 42),Z6146,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3094,Z6837,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),Z4184,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5257,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2345,Z6276,Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z7120,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4541 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1539 90),(R Z5706 u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2569 113),Z6535,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,(R Z7290 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z764 15),(R Z4807 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1859 100),Z6022,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2814 63),Z6669,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3699,Z7726,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7762,(R u65 Z21 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4892 u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6059,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2952 113),Z6700,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4007 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5089,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2203,(R Z6184 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3127 63),Z6896,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4318,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1400,Z5431,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6342,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z7172,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z697,Z4692,Z697,Z697⟩,⟨(R u24 Z1624 24),(R Z5853 u112 112),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2652,Z6564,Z2652,Z2652⟩,⟨Z3553,(R Z7568 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7836,(R u1 Z40 1)⟩,⟨Z964,Z4924,Z964,Z964⟩,⟨(R u102 Z1968 102),Z6087,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u90 Z3006 90),Z6742,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z291 102),Z4064,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1180 u88 88),Z5147,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2246 42),(R Z6214 u82 82),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3177,Z7000,Z3177,Z3177⟩⟩,⟨⟨Z568,Z4364,Z568,Z568⟩,⟨Z1468,(R Z5496 u120 120),Z1468,Z1468⟩,⟨(R u49 Z2524 49),(R Z6451 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R (R Z7235 u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),(R Z4738 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,Z5960,Z1712,Z1712⟩,⟨Z2700,Z6595,Z2700,Z2700⟩,⟨Z3602,(R Z7647 u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z981 24),Z4979,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2125,(R Z6122 u92 92),Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R Z6819 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4130,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1260 u26 26),Z5235,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2303,(R Z6246 u92 92),Z2303,Z2303⟩,⟨Z3215,Z7101,Z3215,Z3215⟩⟩,⟨⟨(R Z612 u92 92),Z4492,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5647 u112 112) u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2541,(R Z6492 u92 92),Z2541,Z2541⟩,⟨Z3375,(R Z7267 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R Z4771 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1847 100),Z5998,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2775 u22 22),Z6627,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3645,Z7692,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z3958 u112 112),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5045,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u42 Z2147 42),Z6151,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3099,Z6843,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),Z4209,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5264 u112 112),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2351,Z6283,Z2351,Z2351⟩,⟨(R u63 Z3239 63),Z7126,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4546,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5739 u112 112),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R Z2593 u82 82),Z6540,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3467,Z7356,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z768 15),(R Z4812 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6027,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2824 63),Z6675,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3718,Z7731,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,Z7766,(R u65 Z25 65)⟩,⟨Z939,(R (R Z4899 u72 72) u112 112),Z939,Z939⟩,⟨(R u102 Z1956 102),Z6066,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2958 113),Z6707,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4030 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5099 u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2214,(R Z6191 u82 82),Z2214,Z2214⟩,⟨(R u63 Z3140 63),(R Z6912 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4326,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1404,Z5441,Z1404,Z1404⟩,⟨(R Z2475 u40 40),Z6411,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3267 63),(R Z7194 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,Z4708,Z710,Z710⟩,⟨(R Z1655 u92 92),(R Z5860 u120 120),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2670 u36 36),Z6570,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3560,Z7591,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7841,(R u1 Z44 1)⟩,⟨Z969,(R Z4933 u112 112),Z969,Z969⟩,⟨Z1990,Z6092,Z1990,Z1990⟩,⟨(R u63 Z3019 63),(R (R Z6752 u82 82) u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4080,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u24 Z1189 24),Z5186,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u42 Z2254 42),(R Z6219 u82 82),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3195,(R Z7043 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z581,Z4426,Z581,Z581⟩,⟨Z1473,(R Z5505 u112 112),Z1473,Z1473⟩,⟨(R u113 Z2528 113),(R Z6458 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3322,(R Z7243 u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z736 15),(R Z4746 u72 72),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1765,Z5968,Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6608,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R Z7651 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z985,Z4989,Z985,Z985⟩,⟨(R Z2134 u106 106),Z6131,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3071,(R Z6825 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4144,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1267 90),(R Z5243 u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2317,Z6256,Z2317,Z2317⟩,⟨Z3222,(R Z7109 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R Z616 u92 92),(R Z4504 u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u86 Z1528 86),(R Z5655 u103 103),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2545 49),Z6510,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R Z7282 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z755 79),(R Z4779 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6008,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u86 Z2788 86),Z6658,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3661,Z7701,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z3980 u72 72),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u86 Z1051 86),(R Z5054 u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u42 Z2151 42),Z6158,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3109,Z6847,Z3109,Z3109⟩⟩,⟨⟨(R u42 Z472 42),(R Z4224 u103 103),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1357,(R (R Z5289 u103 103) u120 120),Z1357,Z1357⟩,⟨Z2358,Z6298,Z2358,Z2358⟩,⟨(R u127 Z3250 127),Z7134,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4632 u103 103),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,(R (R Z5747 u112 112) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2610 49),Z6549,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3493,Z7387,Z3493,Z3493⟩⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R Z4838 u72 72),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z1885,Z6032,Z1885,Z1885⟩,⟨(R (R Z2855 u103 103) u120 120),Z6682,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3725,Z7737,Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29844 ok29844)
