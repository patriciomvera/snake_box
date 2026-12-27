import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s23332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 9150269686876188377104) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 9150566945342316298294) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 8117450179329202356244) (lf 16577781927) (lf 16577781927))) (node (node (lf 756688309946728580) (lf 3252619) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 32438747488267) (lf 83570400264216) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858267791) (lf 136354072559706) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194641) (lf 114360350015526) (lf 7584194641) (lf 7584194641))) (node (node (lf 5570207763) (lf 92369915838504) (lf 5570207763) (lf 5570207763)) (node (lf 7583637521) (lf 927833887449907240) (lf 7583637521) (lf 7583637521)) (node (lf 990909030104334484) (lf 860288695306485802) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315739) (lf 8707800054874742849596) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 113260637044800) (lf 12550643867) (lf 12550643867)) (node (lf 11511308769138242404392) (lf 102262098051116) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1843297) (lf 15839256684) (lf 1843297) (lf 1843297)) (lf 3326211))) (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 10773348923201055662114) (lf 79172353753104) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 56630687899719) (lf 16643981376) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425608) (lf 8707610890496253411364) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 7315234859) (lf 900803495874592792) (lf 7315234859) (lf 7315234859)) (node (lf 62127843434513) (lf 9298140915524447191126) (lf 62127843434513) (lf 62127843434513)) (node (lf 2040051) (lf 8707709972986590625834) (lf 2040051) (lf 2040051))) (node (node (lf 10182981044251920580612) (lf 92369916395560) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 900812289283194920) (lf 12550824083) (lf 12550824083)) (node (lf 67626206978123) (lf 1062972119552196658) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980484317) (lf 120959433146436) (lf 16980484317) (lf 16980484317))) (node (node (lf 103914386186389) (lf 13825761358) (lf 103914386186389) (lf 103914386186389)) (node (lf 67624059232299) (lf 1135017065582231596) (lf 67624059232299) (lf 67624059232299)) (node (lf 843843) (lf 8707601870102859120652) (lf 843843) (lf 843843)) (lf 3490073))) (node (node (node (lf 1351813) (lf 3408215) (lf 1351813) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 981863889644290064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 119860189937736) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 7305757420083579682852) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 107212048302096) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59927477723149) (lf 85766202294300) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 12819005460) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 107764085456946) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659603) (lf 113262784528428) (lf 5838659603) (lf 5838659603)) (node (lf 1548437) (lf 7822347321140702724136) (lf 1548437) (lf 1548437)) (node (lf 68725987057755) (lf 13154115652) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105535) (lf 127557308317776) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 113260637323342) (lf 778273) (lf 778273)) (node (lf 35738221912093) (lf 119854284357676) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 8560172032700990390284) (lf 1990819) (lf 1990819)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 7046766631) (lf 1116971880479064080) (lf 7046766631) (lf 7046766631)) (node (lf 129207314800843) (lf 123159127523406) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906717924) (lf 8707800041680603316260) (lf 15906717924) (lf 15906717924))) (node (node (lf 11745222791) (lf 89620399128600) (lf 11745222791) (lf 11745222791)) (node (lf 3154485265) (lf 85769423683612) (lf 3154485265) (lf 3154485265)) (node (lf 8929206032956583854226) (lf 12819136548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1693419988264484920) (lf 115461069619256) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10330428900450345598996) (lf 107214061568046) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361651925158) (lf 1008901980485435436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 1004423676739420234) (lf 139103322218653) (lf 139103322218653)) (lf 8658034801)) (node (node (lf 1826967) (lf 119859854573658) (lf 1826967) (lf 1826967)) (node (lf 516143) (lf 9150566940944269787182) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 6936723450620822208532) (lf 15906676901) (lf 15906676901)) (lf 3359031)))) (node (node (node (node (lf 90119) (lf 3260741) (lf 90119) (lf 90119)) (node (lf 15100813457) (lf 6420223621556246741008) (lf 15100813457) (lf 15100813457)) (node (lf 11953940559313576148996) (lf 8043744288718243676218) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 111060607123476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900812294652559494) (lf 3449251) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 90068884532266470469812234) (lf 819738699360550936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532684431) (lf 16643981424) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896947) (lf 127554489745446) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013707411) (lf 878301994170105896) (lf 12013707411) (lf 12013707411)) (node (lf 11216124825265393434640) (lf 1008898681950535720) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12618104422856248672278) (lf 12819185706) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 127555966140476) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 10939662400) (lf 12550627467) (lf 12550627467)) (node (lf 101717107875993) (lf 113254932676652) (lf 101717107875993) (lf 101717107875993)) (node (lf 106390194929471084095471648) (lf 1062977062656868447) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (node (lf 11342749829) (lf 783705507516235792) (lf 11342749829) (lf 11342749829)) (node (lf 127008023060679) (lf 1117005965339246656) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129196200) (lf 7305676355290286866468) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13624500363) (lf 89619861700624) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898317) (lf 10201464856) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192721) (lf 1564767) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980582629) (lf 8707746001783609655338) (lf 16980582629) (lf 16980582629))) (node (node (lf 10537312403) (lf 107214061027372) (lf 10537312403) (lf 10537312403)) (node (lf 1515699) (lf 963862685005905960) (lf 1515699) (lf 1515699)) (node (lf 104576584825608357357895706) (lf 14966784056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513899808129212) (lf 7748569368537659473990) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638221) (lf 14362632278) (lf 103914654638221) (lf 103914654638221)) (node (lf 7010609527555859234970) (lf 14630469676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 8707610877302113878028) (lf 1925349) (lf 1925349)) (lf 3490077))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707719) (lf 109960827043856) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399367) (lf 138551887888456) (lf 14027399367) (lf 14027399367)) (node (lf 15772246187) (lf 8707709969688055742500) (lf 15772246187) (lf 15772246187))) (node (node (lf 85771370446980) (lf 83567380365336) (lf 85771370446980) (lf 85771370446980)) (node (lf 7449468967) (lf 1008892084880769052) (lf 7449468967) (lf 7449468967)) (node (lf 102158438020455122562727954) (lf 1062954525352886292) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 127555295051826) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893319) (lf 123158389325868) (lf 10268893319) (lf 10268893319)) (node (lf 31339772796967) (lf 954855487496159272) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 1044942878508122180) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 127557442535506) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 1008922875703066708) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11658630518499585654812) (lf 138546787516460) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7315726437) (lf 8707754992490189996044) (lf 7315726437) (lf 7315726437)) (lf 3260715))) (node (node (node (lf 10268844167) (lf 3211625) (lf 10268844167) (lf 10268844167)) (node (lf 57728185999397) (lf 6715371531134182948888) (lf 57728185999397) (lf 57728185999397)) (node (lf 981897982089117834) (lf 117661971955796) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 878297595318222876) (lf 5435957261) (lf 5435957261)) (node (lf 7583686697) (lf 116558702215196) (lf 7583686697) (lf 7583686697)) (node (lf 51132995624981) (lf 1044940127917113380) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018089) (lf 8707908139066776682552) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268893333) (lf 981891933365026870) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 900819985864507436) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520860) (lf 13960208464) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8657969217)) (node (node (lf 1318945) (lf 123158389456992) (lf 1318945) (lf 1318945)) (node (lf 4362575929) (lf 837769593765707830) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 8117333085738890510356) (lf 1892455) (lf 1892455)) (lf 3211577)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 819734300642869264) (lf 352291) (lf 352291)) (node (lf 954873085387358340) (lf 109958679560256) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807751488355205487820872) (lf 8707800032884510294036) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 837765199679471754) (lf 10201071640) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092566125265038) (lf 963883577471844430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056435) (lf 7674674290458467172394) (lf 2056435) (lf 2056435))) (node (node (lf 12013756563) (lf 900812295390167080) (lf 12013756563) (lf 12013756563)) (node (lf 32439284424723) (lf 783718698434543656) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116066455) (lf 1062972119015325738) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227553852) (lf 108864805060676) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 15944730714125) (lf 138549404860480) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622825) (lf 123151745286188) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564941984) (lf 6272631652368769122316) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375377))) (node (node (node (lf 1409392645) (lf 3293521) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 819734304535265296) (lf 30239724216359) (lf 30239724216359)) (node (lf 7896134315035445444742) (lf 1117010363385823296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 8707628904894762926116) (lf 7315742795) (lf 7315742795))) (node (node (lf 80999653353768227677749252) (lf 89619861864464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020201997) (lf 963853890657894424) (lf 3020201997) (lf 3020201997)) (node (lf 114912858284177) (lf 9396019212) (lf 114912858284177) (lf 114912858284177)) (node (lf 2040037) (lf 114360618450986) (lf 2040037) (lf 2040037))) (node (node (lf 14295441557) (lf 10939269164) (lf 14295441557) (lf 14295441557)) (node (lf 1466517) (lf 1116985074618204200) (lf 1466517) (lf 1466517)) (node (lf 138003407855819) (lf 1004418178241675324) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 115462009143366) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730829) (lf 15033720928) (lf 121508719730829) (lf 121508719730829)) (node (lf 9224227823600260169882) (lf 16912449580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 101164465455116) (lf 1925351) (lf 1925351)) (lf 3490079))) (node (node (node (lf 2617434119) (lf 3539291) (lf 2617434119) (lf 2617434119)) (node (lf 8486285992611741450374) (lf 119856431841296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 981894677446475848) (lf 15638077641) (lf 15638077641)) (node (lf 13429788193594314408036) (lf 8560172045895129923620) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 900827138058944536) (lf 5301739535) (lf 5301739535)) (node (lf 131403384938639) (lf 783712101364776988) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211795902611) (lf 882810541331480612) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577650871) (lf 107764488110136) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 138551552344108) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407855654) (lf 1008898683024703528) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718556701) (lf 1004418178912763974) (lf 68725718556701) (lf 68725718556701)) (lf 1958111)) (node (node (lf 1564833) (lf 1135023667417153620) (lf 1564833) (lf 1564833)) (node (lf 16980091067) (lf 837765192497971246) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 115458116829196) (lf 7315693605) (lf 7315693605)) (lf 3309873))) (node (node (node (lf 11342585989) (lf 3178861) (lf 11342585989) (lf 11342585989)) (node (lf 15637749927) (lf 783709901133545496) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 138552693194836) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 7674674288259443916838) (lf 16040943823) (lf 16040943823))) (node (node (lf 14026940559) (lf 10940022812) (lf 14026940559) (lf 14026940559)) (node (lf 4362444841) (lf 7896134290838605381660) (lf 4362444841) (lf 4362444841)) (node (lf 1531270608053633044) (lf 1062972118612672548) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8389615707) (lf 8560172059089269456956) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416458905) (lf 900827140340645946) (lf 12416458905) (lf 12416458905)) (node (lf 31339772715033) (lf 1008906378532012076) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 14093639762) (lf 794719) (lf 794719)) (lf 17249018081)) (node (node (lf 6509830173) (lf 136352529055856) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 1116992771199598646) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 101165002326036) (lf 6912794663) (lf 6912794663)) (lf 3244349)))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 927820693310373904) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 14362001472) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 8707908119275567382548) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 1116976278525181976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434569) (lf 8265123246295321624660) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315731) (lf 7231970447087142141994) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 954870334661230632) (lf 1220629) (lf 1220629)) (node (lf 11289920815357025861650) (lf 819747498674798632) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553853078) (lf 1004418177570586674) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598973) (lf 8560226106682844512324) (lf 16980598973) (lf 16980598973))) (node (node (lf 51131384569869) (lf 1008916278633300040) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064487979) (lf 927851479636181036) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 7305649320498383061004) (lf 876645) (lf 876645)) (lf 3227925))) (node (node (node (lf 4630683653) (lf 3342675) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137479) (lf 9664200720) (lf 56628540137479) (lf 56628540137479)) (node (lf 1646665) (lf 138546787516480) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 7305739405685070168100) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887652997285959254020) (lf 13087408144) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7315234829) (lf 756690503600504860) (lf 7315234829) (lf 7315234829)) (node (lf 1008921229322158224) (lf 860280997248581652) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2072789) (lf 129753781469226) (lf 2072789) (lf 2072789))) (node (node (lf 1237015) (lf 109964249595948) (lf 1237015) (lf 1237015)) (node (lf 1515685) (lf 113260972589096) (lf 1515685) (lf 1515685)) (node (lf 9224371956933029609626) (lf 1004413780731969604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 8707908146763358076998) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 16913031292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311931) (lf 116555749425196) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 8707709956493916209164) (lf 1990891) (lf 1990891)) (lf 3227941))) (node (node (node (lf 1237127) (lf 3440993) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 954842293356625936) (lf 2751782949) (lf 2751782949)) (node (lf 12175256455500754599946) (lf 1135017065582559304) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788191944845590572) (lf 8707755005684329529380) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745239183) (lf 963859940656201752) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664227982) (lf 100066027552796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 909817291058266148) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926621024313) (lf 8560199078488010473528) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1253401) (lf 13087653934) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 95661806960684) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733455517) (lf 1004418179181199434) (lf 121510733455517) (lf 121510733455517)) (lf 8658067577)) (node (node (lf 1564827) (lf 1135024766928781398) (lf 1564827) (lf 1564827)) (node (lf 1564735) (lf 95665028333614) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 8707908114877520871436) (lf 15638241477) (lf 15638241477)) (lf 3227955))) (node (node (node (lf 11342651537) (lf 3441009) (lf 11342651537) (lf 11342651537)) (node (lf 1044936279962468516) (lf 10200907800) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929432590) (lf 136353804124246) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 8560136018197622521894) (lf 16040714415) (lf 16040714415))) (node (node (lf 936836693155233932) (lf 981891931620196380) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7583834157) (lf 837761893560320040) (lf 7583834157) (lf 7583834157)) (node (lf 14295916693) (lf 12819152934) (lf 14295916693) (lf 14295916693)) (node (lf 16980599027) (lf 8560181066288524214332) (lf 16980599027) (lf 16980599027))) (node (node (lf 6107144219) (lf 102265521045562) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023593) (lf 102258876825644) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 14967079004) (lf 1843423) (lf 1843423)) (lf 3219847)) (node (node (lf 4362346513) (lf 6715299469142098378768) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 119858981978166) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 103364025614356) (lf 15638257831) (lf 15638257831)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 15100813469) (lf 702640709660016656) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 1008906379606097974) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 7748524305053594992660) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022584452) (lf 3375481) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 90067113590792198824411146) (lf 1116976278525018136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131405532717255) (lf 138553095848026) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584161873) (lf 8560226090190170095654) (lf 7584161873) (lf 7584161873))) (node (node (lf 5570453523) (lf 107213658357800) (lf 5570453523) (lf 5570453523)) (node (lf 7583834129) (lf 954855485616783400) (lf 7583834129) (lf 7583834129)) (node (lf 1761367) (lf 1004410480452206634) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 115461338054716) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 113262784528448) (lf 14698127515) (lf 14698127515)) (node (lf 12416639145) (lf 1116994970222805036) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450695248) (lf 15838576735) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3350935))) (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1116971880478507024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834057990151) (lf 16912449600) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117020816129425576) (lf 6789167521225479897124) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898341) (lf 113259898847256) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192777) (lf 1117010363386036310) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980533461) (lf 7674728333653995716650) (lf 16980533461) (lf 16980533461))) (node (node (lf 10182981046450943836164) (lf 107213658914856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16308986035) (lf 11274813480) (lf 16308986035) (lf 16308986035)) (node (lf 51133398212635) (lf 1004418177973239864) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980484285) (lf 127556503011396) (lf 16980484285) (lf 16980484285))) (node (node (lf 121506572230805) (lf 13826023502) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 13825065004) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 7674593209172499939340) (lf 942187) (lf 942187)) (lf 3522841))) (node (node (node (lf 1613957) (lf 3424599) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 1008885487811166224) (lf 100617059377319) (lf 100617059377319)) (node (lf 1477237857751474246) (lf 123158724870216) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16040943787) (lf 7453331372673524531236) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 756694357796782104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 900805692213264412) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 9932890132) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 108863597101106) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659591) (lf 117660831105068) (lf 5838659591) (lf 5838659591)) (node (lf 1351829) (lf 7896134297435675148328) (lf 1351829) (lf 1351829)) (node (lf 53332555816989) (lf 14966882372) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 129756331606096) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 113262784806990) (lf 221207) (lf 221207)) (node (lf 68723839311917) (lf 123152819290156) (lf 68723839311917) (lf 68723839311917)) (node (lf 1597603) (lf 8707745985290935238668) (lf 1597603) (lf 1597603)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 1134986279256981520) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416439435) (lf 13825343566) (lf 120410416439435) (lf 120410416439435)) (node (lf 16913375466) (lf 115459727441956) (lf 16913375466) (lf 16913375466))) (node (node (lf 13892968591) (lf 107212585173016) (lf 13892968591) (lf 13892968591)) (node (lf 7583686701) (lf 109961632350236) (lf 7583686701) (lf 7583686701)) (node (lf 8929206034056095482002) (lf 11006631972) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 120958627840056) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1261038683667218452) (lf 100066497396790) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9076653869361651925142) (lf 95665028186156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266232520916) (lf 1044946171204460618) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658034785)) (node (node (lf 1564815) (lf 1117012567442522202) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 1008901981559586862) (lf 1564859) (lf 1564859)) (node (lf 1876165) (lf 91269397528596) (lf 1876165) (lf 1876165)) (lf 3424567)))) (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (node (lf 1008894837687255184) (lf 756683906530738192) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 97926681115941660810297348) (lf 13422362688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 7748569341049868779540) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900812294652559492) (lf 3473785) (lf 900812294652559492) (lf 900812294652559492)) (node (lf 102816082649227) (lf 819738702581776408) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297862) (lf 16912449648) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255332403) (lf 129753513033766) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161191059) (lf 878304193193394216) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161132302352) (lf 92366493286440) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 12618104422856248573974) (lf 11409285162) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732019261) (lf 129754989428796) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698111115) (lf 13087146048) (lf 14698111115) (lf 14698111115)) (node (lf 136901614297257) (lf 116553870213164) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450596896) (lf 8559955859918876213260) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3260685))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 15369314469) (lf 9150368766067990708240) (lf 15369314469) (lf 15369314469)) (node (lf 127008023109831) (lf 116555749425216) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020815994978472) (lf 7674611236765148987428) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1155085) (lf 107212047745040) (lf 1155085) (lf 1155085)) (node (lf 59927477723179) (lf 7896134288639582126104) (lf 59927477723179) (lf 59927477723179)) (node (lf 12396716473473078771784) (lf 1004392886252634124) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16980582613) (lf 7674737340853250474026) (lf 16980582613) (lf 16980582613))) (node (node (lf 86321931657349) (lf 107214597963820) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685041829) (lf 981877083783823400) (lf 12685041829) (lf 12685041829)) (node (lf 121510733439179) (lf 1062950674377728056) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 114362497499206) (lf 1056887) (lf 1056887))) (node (node (lf 103914386137229) (lf 14362894422) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029098) (lf 15033172012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 93467883945996) (lf 1990885) (lf 1990885)) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 8043681215233716191248) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 8265096218100487585864) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023324234301610) (lf 7453367401470543560740) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 85771571798148) (lf 107212584615960) (lf 85771571798148) (lf 85771571798148)) (node (lf 96218744414351) (lf 85769423519772) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 1062972117538930708) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 103366441533496) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282175639) (lf 10939662380) (lf 12282175639) (lf 12282175639)) (node (lf 31339772796951) (lf 963862686750916648) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057749) (lf 1044942872669577284) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023663) (lf 129756465823826) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 1008922877850550356) (lf 1319067) (lf 1319067)) (node (lf 11658900734477227884572) (lf 1135043453861691436) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047258181) (lf 114358605185036) (lf 7047258181) (lf 7047258181)) (lf 3178801))) (node (node (node (lf 11342585991) (lf 3228009) (lf 11342585991) (lf 11342585991)) (node (lf 7046897705) (lf 756688304577249304) (lf 7046897705) (lf 7046897705)) (node (lf 1053955576127045770) (lf 119860995244116) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 8707908128071660404772) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 878304192388087836) (lf 5436088337) (lf 5436088337)) (node (lf 4362461201) (lf 117658213859356) (lf 4362461201) (lf 4362461201)) (node (lf 46734814781461) (lf 1044925280483532836) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018041) (lf 7305793462074738245692) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393367) (lf 100066497790006) (lf 12416393367) (lf 12416393367)) (node (lf 35737953558569) (lf 12214255660) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135028616763703452) (lf 14966980688) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8657838145)) (node (node (lf 2214830105) (lf 1117015865977405536) (lf 2214830105) (lf 2214830105)) (node (lf 4362543137) (lf 900819985864589366) (lf 4362543137) (lf 4362543137)) (node (lf 7449944167) (lf 8560054943508725055508) (lf 7449944167) (lf 7449944167)) (lf 3277113)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 79169132527632) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 1117002666804314176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820840) (lf 115458653700116) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 1053944579064422562) (lf 927825091357048856) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 9150548944137946316878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990867) (lf 101166478721066) (lf 1990867) (lf 1990867))) (node (node (lf 14161240211) (lf 900827139132686376) (lf 14161240211) (lf 14161240211)) (node (lf 11289668611578869858322) (lf 7379481348182792060968) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108007568553951430) (lf 1004406082942500914) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14020102025499227422780) (lf 8707755023276515573828) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537050976269) (lf 13423108168) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711622809) (lf 7516717100) (lf 16711622809) (lf 16711622809)) (node (lf 9445746397716005126304) (lf 6789140486433576091660) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457297))) (node (node (node (lf 2483134469) (lf 3162451) (lf 2483134469) (lf 2483134469)) (node (lf 25841275035655) (lf 9150404794865009737744) (lf 25841275035655) (lf 25841275035655)) (node (lf 8486430125394151096454) (lf 1117012562409111616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 97867541135396) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887580933094851559428) (lf 107212047908880) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7315234853) (lf 9150566928849641881624) (lf 7315234853) (lf 7315234853)) (node (lf 123709085573265) (lf 14966423564) (lf 123709085573265) (lf 123709085573265)) (node (lf 2040021) (lf 8560226092389193351210) (lf 2040021) (lf 2040021))) (node (node (lf 10537312389) (lf 4496818220) (lf 10537312389) (lf 10537312389)) (node (lf 12685090981) (lf 1134999473396121640) (lf 12685090981) (lf 12685090981)) (node (lf 9224371956933029675210) (lf 12819333180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007711) (lf 8117513257211776352326) (lf 1007711) (lf 1007711))) (node (node (lf 6936696433977169445004) (lf 15033983072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548349) (lf 1008919572671741996) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 8560117989505461846028) (lf 1990887) (lf 1990887)) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 8486322021408760414342) (lf 123154966773776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 9150566955237920948296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 110016824881924623630630956) (lf 8707745998485074772004) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301985295) (lf 10939990040) (lf 5301985295) (lf 5301985295)) (node (lf 855780147877691534) (lf 95667980976156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410819158163) (lf 1004410480049553444) (lf 120410819158163) (lf 120410819158163)) (node (lf 9150697582724241866934) (lf 7674737348549831868472) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159239) (lf 878301994572759086) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 1116985074618597416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890978005) (lf 13289119814) (lf 123709890978005) (lf 123709890978005)) (lf 1958079)) (node (node (lf 1826977) (lf 981902379597906006) (lf 1826977) (lf 1826977)) (node (lf 139100906021021) (lf 900815587818078254) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 8117513225325939146764) (lf 6778560549) (lf 6778560549)) (lf 3326257))) (node (node (node (lf 13490069637) (lf 3244397) (lf 13490069637) (lf 13490069637)) (node (lf 12416524453) (lf 819738698689380376) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139655) (lf 119861129461846) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 101166210285606) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 13087506460) (lf 10805715085) (lf 10805715085)) (node (lf 3020234769) (lf 8043744272225569259548) (lf 3020234769) (lf 3020234769)) (node (lf 14832804051) (lf 1004396186532397094) (lf 14832804051) (lf 14832804051)) (node (lf 8389615675) (lf 8707746011679214305340) (lf 8389615675) (lf 8389615675))) (node (node (lf 828750302635278484) (lf 12483584058) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524279136297) (lf 100063074762796) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 14966997074) (lf 778331) (lf 778331)) (lf 141304157634784)) (node (node (lf 2214797329) (lf 138551552344176) (lf 2214797329) (lf 2214797329)) (node (lf 565315) (lf 109963377180726) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 8117396136133673811988) (lf 16040927463) (lf 16040927463)) (lf 3277117)))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 954842291477250064) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 14630469696) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899561) (lf 6789149506826970382372) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 3020251173) (lf 109961363914776) (lf 3020251173) (lf 3020251173)) (node (lf 44535523123217) (lf 8265123247394833252438) (lf 44535523123217) (lf 44535523123217)) (node (lf 16309182643) (lf 7674692304856976687146) (lf 16309182643) (lf 16309182643))) (node (node (lf 46730922074131) (lf 963877533915988008) (lf 46730922074131) (lf 46730922074131)) (node (lf 12550856883) (lf 9150404808059149271080) (lf 12550856883) (lf 12550856883)) (node (lf 9076798001593970114710) (lf 12819251250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050861) (lf 8707800059272789360708) (lf 17249050861) (lf 17249050861))) (node (node (lf 85837127537679366701088780) (lf 109962102440008) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 33539064487963) (lf 1008916274136809516) (lf 33539064487963) (lf 33539064487963)) (node (lf 942181) (lf 7674584201973245181964) (lf 942181) (lf 942181)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 927820693310537744) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 113263120072776) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 101166076067876) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997286160605188) (lf 927831143100301328) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 33538124849165) (lf 756690506821730332) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912791167120) (lf 1004396185324437524) (lf 114912791167120) (lf 114912791167120)) (node (lf 1135043461781422292) (lf 8707908131370195288106) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 1677910023) (lf 1335340) (lf 1677910023) (lf 1677910023)) (node (lf 1515669) (lf 117659019165736) (lf 1515669) (lf 1515669)) (node (lf 9224371956382669815962) (lf 1004418178778546244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 8707800062571324244042) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 981897981551394894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 33539064438813) (lf 1008923970718318636) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 7674728317161321299980) (lf 1925315) (lf 1925315)) (lf 3260709))) (node (node (node (lf 1368199) (lf 3473761) (lf 1368199) (lf 1368199)) (node (lf 31338833174565) (lf 8043744265628499492880) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328513094792527882) (lf 116562057658446) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314358828) (lf 111061680865316) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892722831) (lf 963877532842246168) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 819740901605031964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056162730178) (lf 1004413778584485924) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1693423836756623464) (lf 114361557975096) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 31337759301653) (lf 927848737299611694) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669479) (lf 900815587817930796) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 13557555274) (lf 139103053766813) (lf 139103053766813)) (lf 8658067569)) (node (node (lf 1826971) (lf 1008926174237950042) (lf 1826971) (lf 1826971)) (node (lf 532543) (lf 1116988373153087534) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 90169885884436) (lf 15638241445) (lf 15638241445)) (lf 3277107))) (node (node (node (lf 13490135185) (lf 3457393) (lf 13490135185) (lf 13490135185)) (node (lf 1400875) (lf 927825091356885016) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 138552827412566) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1076488969238724782) (lf 107763280150566) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1204243) (lf 1008913529384468508) (lf 1204243) (lf 1204243)) (node (lf 7583670289) (lf 92363272060968) (lf 7583670289) (lf 7583670289)) (node (lf 14832804037) (lf 14966636582) (lf 14832804037) (lf 14832804037)) (node (lf 16980599019) (lf 111063291478076) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 107214866874426) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023577) (lf 900822184887795756) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 15570821224) (lf 1827035) (lf 1827035)) (lf 3227907)) (node (node (lf 6509830161) (lf 684626312492679184) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 12214730806) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 8117414150532183326740) (lf 16040911047) (lf 16040911047)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 10805780625) (lf 702640711002193936) (lf 10805780625) (lf 10805780625)) (node (lf 11953940565910847266882) (lf 1116992771199991862) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908841) (lf 108861583835156) (lf 1908841) (lf 1908841))) (node (node (lf 900812294115606660) (lf 3408249) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 90068884532267570048622626) (lf 783709902341521432) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 113813078204559) (lf 15033303136) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184976) (lf 8707800042780114944038) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10134659219) (lf 878297596123529256) (lf 10134659219) (lf 10134659219)) (node (lf 11215908652483279650832) (lf 963862685005742120) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 12618104422856248672326) (lf 1004413778987139114) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846250203) (lf 8117513251714218213436) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 117658683621440) (lf 12550627475) (lf 12550627475)) (node (lf 12416639129) (lf 109955995140140) (lf 12416639129) (lf 12416639129)) (node (lf 12986944728738600452128) (lf 15839518828) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3424519))) (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 10773348921001831055364) (lf 783705504295010320) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 963883575726948416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 6936741473815424745508) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476885643) (lf 1597475) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 117657945423896) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 9150593986731289870426) (lf 53331750363153) (lf 53331750363153)) (node (lf 2072819) (lf 107763548586026) (lf 2072819) (lf 2072819))) (node (node (lf 86321931657363) (lf 1135014319756378152) (lf 86321931657363) (lf 86321931657363)) (node (lf 102816619585683) (lf 927833887450071080) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072629275) (lf 12819300408) (lf 67626072629275) (lf 67626072629275)) (node (lf 16980353213) (lf 129755526299716) (lf 16980353213) (lf 16980353213))) (node (node (lf 103914386186381) (lf 14228414548) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399583387) (lf 14227767340) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 91268860657676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 79172353916944) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477237857751474244) (lf 13422690376) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 16846250187) (lf 7674692301558441803812) (lf 16846250187) (lf 16846250187))) (node (node (lf 79174300680324) (lf 878294296514854936) (lf 79174300680324) (lf 79174300680324)) (node (lf 3154468903) (lf 10469343260) (lf 3154468903) (lf 3154468903)) (node (lf 50033618214931) (lf 14966489108) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130775) (lf 114361155321906) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 119859854393388) (lf 5838921751) (lf 5838921751)) (node (lf 846777896962130068) (lf 8043708250025619996712) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 68725718605909) (lf 1004423676336767044) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 8707908152260916215888) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 963886881576763476) (lf 778267) (lf 778267)) (node (lf 68723839311901) (lf 1117015860944044076) (lf 68723839311901) (lf 68723839311901)) (node (lf 8929278100447367282850) (lf 7674737324360576057356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3260771) (lf 13355901063) (lf 13355901063)) (node (lf 3825541157) (lf 702645107706527768) (lf 3825541157) (lf 3825541157)) (node (lf 129206509461643) (lf 136353267253326) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554371817700) (lf 120957285662756) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1187857) (lf 878294296783290396) (lf 1187857) (lf 1187857)) (node (lf 4362461225) (lf 7896107269240841109532) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 14966620196) (lf 1744981) (lf 1744981)) (node (lf 1693423836756508728) (lf 127555697705016) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 1261038684137005078) (lf 12215148598) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 9076653869361651826838) (lf 1116988373152940076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008927827197329564) (lf 1062960569982378058) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658034753)) (node (node (lf 1826959) (lf 1135026965952036954) (lf 1826959) (lf 1826959)) (node (lf 1564855) (lf 1116988373153480750) (lf 1564855) (lf 1564855)) (node (lf 1876133) (lf 8707610881700160389140) (lf 1876133) (lf 1876133)) (lf 3506487)))) (node (node (node (node (lf 155659) (lf 3342661) (lf 155659) (lf 155659)) (node (lf 303139) (lf 756683909751963664) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 927851479636181056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129453998121) (lf 114359142055956) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 9150404799263056248856) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191291231262545068174) (lf 7896161339924160348238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7718199347) (lf 8707908129171172032550) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 92369916002344) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835160998084624) (lf 1116985074618040360) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 135804116164807) (lf 14966669354) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 8707908141265799938108) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 136350381572160) (lf 14698373275) (lf 14698373275)) (node (lf 136901614297241) (lf 117653516058668) (lf 136901614297241) (lf 136901614297241)) (node (lf 1153045214564942032) (lf 8707529812508821061644) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293453))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026913085091496068) (lf 819734301314039824) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211393151111) (lf 981902372551442496) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 93469494558756) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559947) (lf 878297594512916496) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964941) (lf 927825093638864920) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716465226540187664) (lf 1004396184787566604) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2072825) (lf 108863060230186) (lf 2072825) (lf 2072825))) (node (node (lf 10537345173) (lf 107214866432044) (lf 10537345173) (lf 10537345173)) (node (lf 1548467) (lf 1008898681950699560) (lf 1548467) (lf 1548467)) (node (lf 138003542139091) (lf 1004410481660166204) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 8560226107782356140102) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 14631067738) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150620029082) (lf 917548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 8707628891700623392780) (lf 1876163) (lf 1876163)) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 900799097828081680) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027399365) (lf 9298122893429356281928) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 7674728330355460833316) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 878301993096364056) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 1116978477548273692) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953392339) (lf 860280998322323492) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781975) (lf 8560136028093227171896) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429659287) (lf 136350381572140) (lf 14429659287) (lf 14429659287)) (node (lf 31339772698647) (lf 981877085260431400) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555767837) (lf 1062957271447494724) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023647) (lf 129757942218856) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 116561319690324) (lf 1319063) (lf 1319063)) (node (lf 11658900736126696652828) (lf 100067235512366) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7047258149) (lf 8560226075896518934540) (lf 7047258149) (lf 7047258149)) (lf 3211569))) (node (node (node (lf 11342651527) (lf 3309929) (lf 11342651527) (lf 11342651527)) (node (lf 11342766245) (lf 756688307798474776) (lf 11342766245) (lf 11342766245)) (node (lf 1053962173196812426) (lf 123159530176596) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 93469628776486) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512728588) (lf 89620667170844) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7583834159) (lf 119857237147676) (lf 7583834159) (lf 7583834159)) (node (lf 51132995510293) (lf 1062954526426628132) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712016057) (lf 7674728343549600366652) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805780629) (lf 107214598438966) (lf 10805780629) (lf 10805780629)) (node (lf 35737953558553) (lf 954863182198259756) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135030266232471708) (lf 1062972121565462608) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249050873)) (node (node (lf 2214830097) (lf 1135030264486920288) (lf 2214830097) (lf 2214830097)) (node (lf 8657575993) (lf 954863182198341686) (lf 8657575993) (lf 8657575993)) (node (lf 7047274567) (lf 97866467393556) (lf 7047274567) (lf 7047274567)) (lf 3326265)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 900799095143497744) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 13825065024) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 120956211920916) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033271307) (lf 3375485) (lf 5033271307) (lf 5033271307)) (node (lf 1053937981793255562) (lf 963853888912883736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712209) (lf 9298122896727891165262) (lf 1712209) (lf 1712209)) (node (lf 1990835) (lf 8560118005998136262698) (lf 1990835) (lf 1990835))) (node (node (lf 14161436819) (lf 13087604776) (lf 14161436819) (lf 14161436819)) (node (lf 11289920815357227327522) (lf 783718701655769128) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 999917328870719638) (lf 1004410480989077554) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025498287898684) (lf 111063828348996) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 51129237020685) (lf 13423370312) (lf 51129237020685) (lf 51129237020685)) (node (lf 136901614182553) (lf 136347495432236) (lf 136901614182553) (lf 136901614182553)) (node (lf 1153045214564843680) (lf 6936714439023520940044) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178773))) (node (node (node (lf 4630618117) (lf 3227987) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199943) (lf 837748703044780048) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 123152819290176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266859) (lf 8707664933691781955620) (lf 8255266859) (lf 8255266859))) (node (node (lf 9887652990688889487364) (lf 900827137522073616) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094009357) (lf 1116976278525575192) (lf 4094009357) (lf 4094009357)) (node (lf 123709085524113) (lf 1062972117002059788) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980418773) (lf 8707800044979138199594) (lf 16980418773) (lf 16980418773))) (node (node (lf 14295474325) (lf 13086752812) (lf 14295474325) (lf 14295474325)) (node (lf 12685090965) (lf 109962437656616) (lf 12685090965) (lf 12685090965)) (node (lf 8191345281055680184474) (lf 14966816828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 974943) (lf 8560235114981610897478) (lf 974943) (lf 974943))) (node (node (lf 8117288054694580748428) (lf 1335408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026797) (lf 113257214492716) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 8707691942095406694412) (lf 1892547) (lf 1892547)) (lf 3178789))) (node (node (node (lf 9666409167489918418951) (lf 3375457) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 8486322024707295297670) (lf 9664593936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 9298140907827865796680) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 108862657576996) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731956875) (lf 13087473688) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260774) (lf 9297942725255005323292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 891817740586237988) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 108863999754296) (lf 2039929) (lf 2039929))) (node (node (lf 14429642887) (lf 95668450885678) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 819750793317302316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 13288333382) (lf 139103322218715) (lf 139103322218715)) (lf 9445859000902036996286)) (node (node (lf 1269911) (lf 117658683834454) (lf 1269911) (lf 1269911)) (node (lf 16980091037) (lf 11677466670) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 127552744914956) (lf 15906709733) (lf 15906709733)) (lf 3162419))) (node (node (node (lf 13490135173) (lf 3342701) (lf 13490135173) (lf 13490135173)) (node (lf 15637749925) (lf 83567179038744) (lf 15637749925) (lf 15637749925)) (node (lf 44535523139599) (lf 123159664394326) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911055) (lf 8560118003799113007142) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 927848736091652124) (lf 14026940557) (lf 14026940557)) (node (lf 7583670313) (lf 783718697226567720) (lf 7583670313) (lf 7583670313)) (node (lf 121510330785941) (lf 1004411579695415334) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255332443) (lf 7674737350748855124028) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 1116992771199516716) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 1062972121699680338) (lf 778327) (lf 778327)) (lf 3162371)) (node (node (lf 4362346521) (lf 684626311150501904) (lf 4362346521) (lf 4362346521)) (node (lf 581699) (lf 8043681236124437119030) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 8560117993903508357140) (lf 16577798375) (lf 16577798375)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 963849490866208784) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 15033172032) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474212521) (lf 91270471270436) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 4094009387) (lf 7896107267041817853976) (lf 4094009387) (lf 4094009387)) (node (lf 62128917192783) (lf 981902374027870294) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980582643) (lf 103365502009386) (lf 16980582643) (lf 16980582643))) (node (node (lf 46731190542357) (lf 981891932425502760) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 837761893963087912) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 11946156082) (lf 1794139) (lf 1794139)) (node (lf 17249050845) (lf 115461874925636) (lf 17249050845) (lf 17249050845))) (node (node (lf 85837127663781805736280084) (lf 109964249923656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 67624059232307) (lf 109958679560236) (lf 67624059232307) (lf 67624059232307)) (node (lf 876647) (lf 90169349013516) (lf 876647) (lf 876647)) (lf 3326229))) (node (node (node (lf 1155205) (lf 3424597) (lf 1155205) (lf 1155205)) (node (lf 88859811120685952419553314) (lf 954842291477413904) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 116561655005256) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 8560118002699601379364) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720907) (lf 1008895936393117712) (lf 86321394720907) (lf 86321394720907)) (node (lf 59927477723173) (lf 783712100156801052) (lf 59927477723173) (lf 59927477723173)) (node (lf 123159329751184) (lf 1004411578487455764) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023543) (lf 101167015591986) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 1597484) (lf 3691192343) (lf 3691192343)) (node (lf 12684927125) (lf 123156577386536) (lf 12684927125) (lf 12684927125)) (node (lf 1810525) (lf 13153894463) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 8560235120479169036368) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 1008919577168183374) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860077) (lf 117655261069356) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 107761535320076) (lf 1925283) (lf 1925283)) (lf 3309861))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 57727112241189) (lf 963849492611383312) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519691862294538) (lf 117661569302606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554371817700) (lf 114360215797796) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222795) (lf 981891931351760920) (lf 11745222795) (lf 11745222795)) (node (lf 3154485289) (lf 9297978754052024352796) (lf 3154485289) (lf 3154485289)) (node (lf 8043744303020015894674) (lf 1004418176631062564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259417144) (lf 8560226100085774745656) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 31338296188949) (lf 981891932828155950) (lf 31338296188949) (lf 31338296188949)) (node (lf 100617327796375) (lf 11677319212) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218709) (lf 13556768842) (lf 139103322218709) (lf 139103322218709)) (lf 8658067553)) (node (node (lf 1237135) (lf 1008926176385433690) (lf 1237135) (lf 1237135)) (node (lf 516155) (lf 900815590502498350) (lf 516155) (lf 516155)) (node (lf 1941733) (lf 8117306064141126238228) (lf 1941733) (lf 1941733)) (lf 3309875))) (node (node (node (lf 13490266257) (lf 3482023) (lf 13490266257) (lf 13490266257)) (node (lf 32438747504683) (lf 963853888912719896) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858300615) (lf 123159932829786) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 8560172046994641551398) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1812111379) (lf 107212853608476) (lf 1812111379) (lf 1812111379)) (node (lf 4362412049) (lf 900812289283031080) (lf 4362412049) (lf 4362412049)) (node (lf 14832803989) (lf 860285396771553322) (lf 14832803989) (lf 14832803989)) (node (lf 16980599003) (lf 114361826410556) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 109962102112320) (lf 10537361555) (lf 10537361555)) (node (lf 66524279021593) (lf 12482723884) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 15570108511) (lf 1827031) (lf 1827031)) (lf 3285391)) (node (node (lf 6510092321) (lf 8043465042451602014224) (lf 6510092321) (lf 6510092321)) (node (lf 1630403) (lf 7896134305132256542774) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 8560136008302017871892) (lf 16040911015) (lf 16040911015)) (lf 3506497))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (node (lf 15100813465) (lf 756683905188560912) (lf 15100813465) (lf 15100813465)) (node (lf 11953868501719538221060) (lf 102262098100282) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66528037642341) (lf 7748542319452104507412) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 900812294652477572) (lf 3424633) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 90068884478223274941366282) (lf 783709905562746904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 138553498501216) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 115459861659686) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 819747502097350696) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161132335144) (lf 981877083783659560) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12617996332616565440534) (lf 1004418177033715754) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846119099) (lf 120958896275516) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 123156241842240) (lf 14698111123) (lf 14698111123)) (node (lf 16711622839) (lf 524332) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 1062972122370768988) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178765))) (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 8264925050528321617936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118211393167559) (lf 113257214492736) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150634525732254580904) (lf 7231889378995314442276) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13624369291) (lf 878294295977984016) (lf 13624369291) (lf 13624369291)) (node (lf 59926403964965) (lf 119856968712216) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843385361) (lf 1117012562409291866) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990869) (lf 8560172049193664806954) (lf 1990869) (lf 1990869))) (node (node (lf 10268876947) (lf 95668450738220) (lf 10268876947) (lf 10268876947)) (node (lf 8929061901273685835922) (lf 954855485616947240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 12348809272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 8707908145663846449220) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506840682645) (lf 14228676692) (lf 121506840682645) (lf 121506840682645)) (node (lf 102816351084699) (lf 14362001452) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 8560036924712169029644) (lf 1892581) (lf 1892581)) (lf 3391773))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 127005338443943) (lf 1116971880478670864) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 136352864600136) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 103365099356196) (lf 16846250155) (lf 16846250155))) (node (node (lf 85771571798154) (lf 89620398571544) (lf 85771571798154) (lf 85771571798154)) (node (lf 3154468879) (lf 963856087935975452) (lf 3154468879) (lf 3154468879)) (node (lf 102158438002440724053245970) (lf 1044940126843371540) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 120958225186866) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893331) (lf 123156241842220) (lf 10268893331) (lf 10268893331)) (node (lf 1499191) (lf 927833889731887144) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 1044942872669356095) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 120960372670546) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 981901280086278228) (lf 188431) (lf 188431)) (node (lf 68723570745373) (lf 136347495825452) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 8560181039900245147660) (lf 1876069) (lf 1876069)) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 7046766629) (lf 756688303235072024) (lf 7046766629) (lf 7046766629)) (node (lf 1053962173398212802) (lf 138552290541646) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913375460) (lf 127554355527716) (lf 16913375460) (lf 16913375460))) (node (node (lf 5435957263) (lf 107212853051420) (lf 5435957263) (lf 5435957263)) (node (lf 3154452497) (lf 113260167282716) (lf 3154452497) (lf 3154452497)) (node (lf 51132995625029) (lf 1004423674189283364) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130793) (lf 129754720993336) (lf 16712130793) (lf 16712130793))) (node (node (lf 1261038684137005076) (lf 13087719478) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 9076653868811560468630) (lf 100059853537324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9298167940976811344028) (lf 1062972121162809418) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8657969249)) (node (node (lf 8191210140627507527822) (lf 123156241973344) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564847) (lf 7822257256844736544822) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 93468420816916) (lf 15369543845) (lf 15369543845)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 783705503087034384) (lf 319523) (lf 319523)) (node (lf 1026937276696404162) (lf 963880277192015936) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66527500509225) (lf 8560226080294565445652) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 129204361715851) (lf 900803493190172696) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092566125297806) (lf 8265105228598277226574) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023667) (lf 7231952432688632627242) (lf 2023667) (lf 2023667))) (node (node (lf 14161207443) (lf 107213658521640) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1134999473395957800) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1004423674591936554) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553884) (lf 7748524331441874059332) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1286173) (lf 136352529055808) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 119852807749676) (lf 12416524441) (lf 12416524441)) (node (lf 1013431976714698912) (lf 6125057699778824273932) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326221))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 8043600150440423374864) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 117655261069376) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255283307) (lf 8560054952304818077732) (lf 8255283307) (lf 8255283307))) (node (node (lf 24740957921293) (lf 878301992559493136) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094009381) (lf 8043744270026546003992) (lf 4094009381) (lf 4094009381)) (node (lf 123709085573321) (lf 12818939916) (lf 123709085573321) (lf 123709085573321)) (node (lf 16711983317) (lf 8707755008982864412714) (lf 16711983317) (lf 16711983317))) (node (node (lf 117108525703317) (lf 4295327779) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466533) (lf 92366493450280) (lf 1466533) (lf 1466533)) (node (lf 121510733439131) (lf 1004413780195098684) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 8707800060372300988486) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730837) (lf 14631329882) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150619963546) (lf 16643981356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 97865930522636) (lf 1876131) (lf 1876131)) (lf 3440927))) (node (node (node (lf 2617368583) (lf 3490139) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 116557896908816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638012101) (lf 8265123239698251857992) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 107763145932836) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3154255887) (lf 89620398735384) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 6862972507520915324956) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092925651) (lf 1004400584444756004) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781943) (lf 7674728341350577111096) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 136352529055788) (lf 12282159251) (lf 12282159251)) (node (lf 65424767508519) (lf 9150566937645734903848) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057693) (lf 1062972120760156228) (lf 68725987057693) (lf 68725987057693)) (lf 2023615)) (node (node (lf 1319055) (lf 1117009268907638868) (lf 1319055) (lf 1319055)) (node (lf 12685107357) (lf 7822239238048180518958) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 8707800028486463782924) (lf 7315693637) (lf 7315693637)) (lf 3244337))) (node (node (node (lf 10268844165) (lf 3342697) (lf 10268844165) (lf 10268844165)) (node (lf 12416524455) (lf 9150341748868272947224) (lf 12416524455) (lf 12416524455)) (node (lf 8634058124478159274122) (lf 14227996756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 97867675353126) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 900827138327379996) (lf 9731956877) (lf 9731956877)) (node (lf 7583686673) (lf 10469900316) (lf 7583686673) (lf 7583686673)) (node (lf 1531274456545771540) (lf 1062939679261450276) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1153058410315186360) (lf 107764756545596) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416393365) (lf 102265520652346) (lf 12416393365) (lf 12416393365)) (node (lf 66524816023607) (lf 963870381587218476) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 14094426194) (lf 1826911) (lf 1826911)) (lf 17249050849)) (node (node (lf 4362346525) (lf 136350381572208) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241696) (lf 100063074844726) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274535) (lf 8707664924895688933396) (lf 7047274535) (lf 7047274535)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 9664036880) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 14227767360) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 129752305074196) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033517067) (lf 3391869) (lf 5033517067) (lf 5033517067)) (node (lf 1053944578863022218) (lf 83570400428056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412361) (lf 1117005965339525198) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 8707691958588081111082) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 927848736896958504) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289920813158002606098) (lf 819747495453573160) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553951382) (lf 1004411580500721714) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599021) (lf 114362363281476) (lf 16980599021) (lf 16980599021))) (node (node (lf 51131384569877) (lf 981894683016511560) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 13422362668) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 7231862344203410636812) (lf 843877) (lf 843877)) (lf 3195157))) (node (node (node (lf 2483200005) (lf 3277139) (lf 2483200005) (lf 2483200005)) (node (lf 56628003266567) (lf 900799095143661584) (lf 56628003266567) (lf 56628003266567)) (node (lf 8486466157489704943750) (lf 136347495825472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 6936804524210208047140) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887652997286160605194) (lf 10939924496) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7315365933) (lf 756690502258327580) (lf 7315365933) (lf 7315365933)) (node (lf 123159329751240) (lf 1004393986301149204) (lf 123159329751240) (lf 123159329751240)) (node (lf 2072805) (lf 127554758180906) (lf 2072805) (lf 2072805))) (node (node (lf 7822122132367603810436) (lf 109962102112300) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548473) (lf 900812291967615016) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029675162) (lf 1004423675799896124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 127556637229126) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615939732) (lf 1597552) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222026781) (lf 1117005965339246636) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 103363488743436) (lf 1892515) (lf 1892515)) (lf 3195173))) (node (node (node (lf 1171591) (lf 3408225) (lf 1171591) (lf 1171591)) (node (lf 1384489) (lf 927820695592353808) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063694914) (lf 1117002666804641864) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314407980) (lf 8560181053094384680996) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956871) (lf 927848735823216664) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260750) (lf 819740898383806492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953375891) (lf 909832139095752740) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295481) (lf 111063023042616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14429905047) (lf 107214061174830) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957927) (lf 837765192095219756) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 14966898758) (lf 123709890977949) (lf 123709890977949)) (lf 2105473)) (node (node (lf 1269903) (lf 117660831318102) (lf 1269903) (lf 1269903)) (node (lf 138551150198940) (lf 1008901980485582894) (lf 138551150198940) (lf 138551150198940)) (node (lf 1908965) (lf 129751768203276) (lf 1908965) (lf 1908965)) (lf 3195187))) (node (node (node (lf 13490266245) (lf 3285391) (lf 13490266245) (lf 13490266245)) (node (lf 15637881001) (lf 900803493190008856) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465358) (lf 14362214486) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 103365233573926) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 954870333855924252) (lf 14027071633) (lf 14027071633)) (node (lf 4362444817) (lf 819747494782402600) (lf 4362444817) (lf 4362444817)) (node (lf 14295916741) (lf 1004417077253636134) (lf 14295916741) (lf 14295916741)) (node (lf 8255135803) (lf 108864268189756) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 3959660571) (lf 3959660571)) (node (lf 35737953443865) (lf 1135007169977434156) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 14765514844) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 6509830169) (lf 6420151563962208682000) (lf 6509830169) (lf 6509830169)) (node (lf 614467) (lf 900819988549009462) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 8707691946493453205524) (lf 15638257863) (lf 15638257863)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 1008885487811002384) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 43435608825863) (lf 917568) (lf 43435608825863) (lf 43435608825863)) (node (lf 136904835670185) (lf 8560036937906308562980) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 3020251149) (lf 8043681219631762702360) (lf 3020251149) (lf 3020251149)) (node (lf 53331750412305) (lf 9150566962934502342742) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712098005) (lf 8560136020396645777450) (lf 16712098005) (lf 16712098005))) (node (node (lf 10182728842672787832836) (lf 1008913530189774888) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16308953267) (lf 837761897184313384) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 14966734898) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050813) (lf 8117513256112264724548) (lf 17249050813) (lf 17249050813))) (node (node (lf 85837127663781805736280076) (lf 1135017070347386952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064422427) (lf 1117002666804314156) (lf 33539064422427) (lf 33539064422427)) (node (lf 942183) (lf 8560027917512914272268) (lf 942183) (lf 942183)) (lf 3424537))) (node (node (node (lf 1220741) (lf 3359063) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 963849490866372624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874311) (lf 117661166649416) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726059) (lf 8707691955289546227748) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720901) (lf 89619862257680) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 819740897712635932) (lf 59926403915789) (lf 59926403915789)) (node (lf 1008921229322158224) (lf 1004417076045676564) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147479) (lf 103366038880306) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838675991) (lf 113260637044780) (lf 5838675991) (lf 5838675991)) (node (lf 1548453) (lf 11275206696) (lf 1548453) (lf 1548453)) (node (lf 53332555817045) (lf 13154902084) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105567) (lf 120960238452816) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 1008919579315667022) (lf 270359) (lf 270359)) (node (lf 68723570860061) (lf 1117010363385823276) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 8117450174931155845132) (lf 1990851) (lf 1990851)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 3825541159) (lf 1008885488885170192) (lf 3825541159) (lf 3825541159)) (node (lf 99740291233317385788735498) (lf 119860592590926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554371817700) (lf 8560226089090658467876) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892706443) (lf 1008913529116033048) (lf 13892706443) (lf 13892706443)) (node (lf 4362461229) (lf 10469507100) (lf 4362461229) (lf 4362461229)) (node (lf 8929188018558074372242) (lf 11006369828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1693423836756623416) (lf 8707800052675719594040) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1261025489527685140) (lf 95668451278894) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7010591510958326464662) (lf 954858784151683116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890928797) (lf 14966931530) (lf 123709890928797) (lf 123709890928797)) (lf 8658067521)) (node (node (lf 1564823) (lf 119857707090010) (lf 1564823) (lf 1564823)) (node (lf 516151) (lf 11677859886) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 8560027921910960783380) (lf 15906676933) (lf 15906676933)) (lf 3326259))) (node (node (node (lf 13490266265) (lf 3506545) (lf 13490266265) (lf 13490266265)) (node (lf 58827026571307) (lf 1008889885857513496) (lf 58827026571307) (lf 58827026571307)) (node (lf 131405666967751) (lf 14630649946) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194665) (lf 7674737338654227218470) (lf 7584194665) (lf 7584194665))) (node (node (lf 3422724115) (lf 1135014318951071772) (lf 3422724115) (lf 3422724115)) (node (lf 7583834153) (lf 11274649640) (lf 7583834153) (lf 7583834153)) (node (lf 14295802005) (lf 1004400584847409194) (lf 14295802005) (lf 14295802005)) (node (lf 16980598971) (lf 8560226102284798001212) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 1597504) (lf 10537361547) (lf 10537361547)) (node (lf 11511056563710617518104) (lf 954865381221548076) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1827023) (lf 15571083368) (lf 1827023) (lf 1827023)) (lf 3318163)) (node (node (lf 10805813401) (lf 684626315713904656) (lf 10805813401) (lf 10805813401)) (node (lf 1663171) (lf 8043744286519220420662) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 107762072190996) (lf 16577781959) (lf 16577781959)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p23332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7a16bc24d04a617f416b500f8072102a423c85f108d1f8e44487e2a01b017c8038250a017177c20b500980ce180c21b500781c20374016440b87e6102a802c0190b5a032a801c5710ed6161a800c55d0b21212e17982f514891bee3b5854d023a2a2437d884a9fff08540208fed0b4e032a425c1ef076e05dc0ce418b831603540f348418ec615d47fe84c31096213444f889910aa21042c381bf0a111eae40087aa9ffb05ec37b84c30a4d3fee37f83aa8b1715c42c54ff99bc639dc0c98da49fef0f940a5835e9feb05f40164fcd90b2221e4448886951315c40f8854d0b0d29a65448fcd14d60dbc5344fcd86f60dd458b4a8986fa0dcc1bc8a8894df0fcc01c81211f9a102a1b8c37114dd2c6e2da802104a50eb61f183ac951b010402d808086e30dc41bb836d16350dc6598837117e129be5468a6f06d62a627f9c10b09c13fc600c802101013fa67f48fec9fdf398c2738e4e9fdb016c1294feb8af615f426d4fe98c0217f43aa431784260c5a7f3c2ef17b53f9637f83ac89bf100426f4983922e235c1bb89829fc7085c2fc824e875f0f8c1d74fe187c61bfc1d74fdf830206e27eec64901520a5a16cc3e705b1185e2e586169fb719dc33985c4880f0fcc2034fd98422024c1444fd78e861ce43774fd598fe322c2a08c849fa7053428b4fcf806a3f3a7e8c211012e0a227e7c5cf0819202e429880a9f9b20343cec7f50f393d9e3018f669f97036407c4fc98ebe0fba7e3c5710ece12a42c44fc587e6173c2044fc38ba218cc10880931f360a1c3e287b49f8308b43b687549f7f0ff42bf857d086d3ef604b82868fab22443ea4fbb822a138a1a9c3df06a5176e2ed80ca9f630ff403080e3086d33de1fe857f1f6233da7dcc3571ecd3ede02380ca9f6b027c23447a78afa199c016817d03cd066e2b8858903361bee42b86f991321e9a116c6fb0df21712065c2150459031e06380130195094610b82509ecf085c7b34f7b8afe038c7bd4fb3813e11b2247c3fd05b2123c7d8c067086d3ebe3fe885d90be21727d0c045020a00b20dec5790abe16420ddc1bb039606f2112c5cd044911f623e8fa08ca719fc3294fad896a16527d5c20d0f6a08927d4c20d04493e9e3bf87b89f4b099c14d82229f3f16b42d3844908653e6e10680331f4936c60ff81728f370adc5d6477d90121df43cd81228023016402b80110eee21ce1d281e69033201c3bfc88110e51dde0d480f3018112061628e9288fb171c2f285e31c763b441f9803b08fa12043de877f10161022240c5e51c76178c768803b0b8e143c2f28e3b0bba0acc773447d8eee179471d85e31da200ec10685dd1dce171c2d685a70872110421e8edb1daa0174219847d1dae18c4240826704491dde2f28e3b0bc63b4401d83f30b8e1ddc20484391f351dde2f28e3b0bba3b9c7cf85e31da200ec2e3880b0efe1ef4287c267044512063de877f1016179471d85e31da200ec1f985c70a1e37c420485e31da2175c77285af0b5a169c6928d290872110421e8edb1daa0174219803f090200b4082816d01ee020a287c7bd0efe202c3da87771032179471d85e31da200ec1f985d71dca171c2d685ab0b4e34946948fa71dae103420484e509d610e4220843d1dc23b6c76a805d086610d428784710902116c22b80950a3a36c4270803d01ea044c04180c303fe079a7d3c5e31da216b42d48fa91f4e11b27d4c5e51c76178c768803b07e6171c2064fa789d613b4771852b1dc13e9615f82269f471b440ab83629f373e6c7d18ed69f373e946928d29006a00e401d8db11be238ec04d8f9b0bb63b6c2208ee49f4b0fcc2e385a7011a009c00d85dd0bae17947738ee51c7618c421e8f9f1daa10cc238845b10321ddc3da88710446183432a4fa39f463b5421e8fa09f47169c013801b086611f476d84411f43175c7724f9f854e0afc749809d1b613e7633f86549f37006c009809901ea020c7ccc16d02d2079a7cbc6d102ae145a7cac1f10392161c3d6889f10a93e4e0918f918f763e3e43b879a8dcf1b9c37487549f1b01242094f8b827e1afc7c4c1651f0f1b8c7c2c7a110be22327c1c1cf039a0b643a583649eff0f7c09e86c106aa1b8c3f0889f1105196e37e85368117027406040898116004404445958af2165232bc3ff1efd166632d85990cad3e0631886589eff1924054846a820b041c08281e69efb1c8c3314f7b8cf2123a7bcc3e705ad3dde2bf867909253dd62bf848e9ee705240f34f7191222062407c777101d001e00380010bde08fa3ecc3fb0fb11f1644887c490d3001c0018633050d1fb60a681e68f071e0c3f648378efa20da3bcc77910d11f6e3be87da8f871f0c44987d69edf224c3e147d98bc613fc20b42d387ce0b4a3e0c8910f811f1e3ec88810f8d3db642d879390fa1e4a333c15102aa00b2331c6670b52198a7b5c153029e00b20a4c149028e00b27b4c6fd030614da7b3c06704a53d960358071005936b615982b1053636b27b1ce69057236727b0ced109ce3b827afc6830d023ba2111c20d04453d764d784c313553d6e3a0873903020eb27acc8ad131622cc1778956915b22b44b082eb11813d567a9897e94933d547ab8c43095229227abc4a3093231827aacc8514aa129462248ad85da0c0c4564f5392b20bb44db4a2b85da0c0c5154f518092105a7a7c1fd07dd) (ReplayFast.packedGroup 6 0x40f284bc181079e06ca84ac3e30302079a849c5570b2542460c083aea11f19e40718490a11b027431f8294a0a30f4c8284fdf9912128c623462b8ac2080c7ef46298c52169c315508b807a0302844c4cd0a2d41d633c9074a10f0b4c0ee83668fcb05943d087e4a10b053c1af508385a60a2c7b55081913e020a192c325200d41fe23b882710b541f62a581f7114141ee0ab8518914340244508712a0f3401c16c507788020ffc29a507581c60b62839cf7b163633da81fd03f104941c60c381e6a0df075c7ba47ab8f561c4a836c1d70a7141a612182d505a61d2c834506b84860b64834c1dd06c933de0718cf6a0cf1e3c406506581520a52831c03f113e00b2830c8a1201110460218410a02307c408e90111511417e2138452909b213442b505da072102a810c76f2041402e3b7900aa0b702fc3d3505982fa05fc0165057830a079a82ac14d0a31414e09e8164a0a306047f0504f8b1640468088166a09b1b243aa504b8ef21eda824c7fd10ba162a823c7b5044d067e0bb83b7033d41163a283aea08718fc14947ed8afa1fb2820c8630ff1204e409885a825704ac092802ca07f210c285503d8b1640440b2503b85a60b643398296a0731efc4064f9587de3e540b250379ed60d9281ac4950b191c1e383853aa06714ec29c84cd0ad940c620d86c3205f0514285502d82960d8a44dc04501851eae3d5889aa0571bdc1d1502982960d92813c05b04a1409614a83b0a04717e41285021840615842c9501f8406165280ec6030869406e15f8f9b1f4e196280cc1ff025e06d280bc11d0339405621384910e961462806c0d91ef1402e2b08f82a0033ebc2c44ffd829605ca7a7c76b1e9d3fa604f80c89f5b081c7d64fc98eea200a7e1c2090b213ef625a8fa5841216527cac7a10ff93e0e10185909eff106c2214f4f86ee131a67bc6791ef129a606c8084914717e47f64809906e2022450c86310ad227e02b805903cd22760e487369133109c28c448f87ce123a44bc5711f29004600d801085af085c16b48418d7e2102449c2171fd1066e0f8819a9123085c80645878ec6161a444c3751efd22062bc900090970bc4425418b8af6062a43ec5731ff90dc6534837090f70f6c7e448778afa33da42fc2bf1f85214e31b8fbc909f07447c14225841a08923bbc03d0eed20062e68fa48627084c189421f841a087a142c21105090a261088288850f0844143445f87ee117a2c4c5710b110d561ef83548483083c120423d841e08f211fc20f047d08ee107823a88b70fdc22d435187be0d42110c20d04410a0e1088282844f0834113431984260c6218ac2130629131e1ed8f4e87df0f6c1f7440987e61022202c3f3080910361f9840c87f30fe4263442587ea1092265c3f9099514a62b9852888ef15dc23b47ad90021eb23ffc8010ffd1f9e40087e68f4720043d141c990be07223d4c85f0f5120a642f8828902b217c42747f590be20523d0c85f0f41003e3fa800e8fa71fd43e947bf8fea1efa3c7c7f50f1d1f7e3fa87de9063214c418478d90a61e32432c87d10f5209e43e8826902721f440940559112015241ec8891079210e44488429023222440848639132225a426c89910991ec644f87b08f03227c3c0483f913e20fa411c89f10451fbe44f87ee8fc3227c3f047f390ee1fca3f5c8770fd520be440882e903b220440e47f191021fc23e7c8810f9d1e264408788905b224c41647e991261fa23e6c8930f991ebe44887ae8eeb22443ba4833912220ca39bc8a30e6d1ece45087368f63227439b45a590ca16923d7c8630b4907263d881c88f5b1ecc0e447858f5e07223c0c7ad039101563c28054801f1e04007477b8ef6003a3bac775001d0e8e1ee83a28a4f15cc29345058aea1412284c5750a11141e2ba85068a1715d4285447b8aee11ea23cc57708f111661fb845888bb0fdc22e445787ee115a264c3f9099140262b885868b0715c42c145858ae21612801c3fb20153ffe0fe90029ff709b47ff4ff387c63fea32dc57b0cb52a361368a8c9fdb085c7f64f5187f63d427e9c57d1fa53f961f18fe49fa310047f94fb98c063ee27e3c1fb1f8d3eee31b8fd09f6b0ffc7da4fb38d363eea7cfc3ff1f653e6e2e88f9a837b080c0de4f8d80ba3e7a7b4c3fb1f19156e2ad8f6885ab0f9c16a42db87ce0b6a249c57f09250a4610c8290852b086414a429384320a4a20ac3fb0829104e1fd84128a6715ec299441187f6104220bc3fb082d103e1fd840e88df0ffc237446987fe11a2233c3ff08cd12362bf848c891715fc24544918afe12421b0c3e506c10d961f2836486cf0f941b344db8802136a1d8c3e307610eae1f183aa87530f8c1d44253842e094a127c217049d095610b8254852f086414b44e38802138a26ec40109b9093610b824c886b0ff421a451b8afa146a28cc57d0a31145e2be851686bf0f941af436387ca0d8a193c21b064d0a6610c8298886f0ff421b443387fa10ca217c3fd085d10c61fe843088d70ffc235446d87fe11b2270c40109c1144e2be85128a2b15f428a45918af2164229dc57b0a7514de2bd85368a6b15ec29a45398af614e22c7c5790b1d16362bc858c8b2715e42c94feb87fa40227dbc5e11f6d3f762008fea963708647ee45c38b862c6a7cbc57d1f2d3e8e1f28fa28fb3012c3ec501382c2404642c879f9112)) (q (ReplayFast.packedGroup 6 0x15fc7da5151910e1eca89fd0e70af2074c0ed857b0fb244fa8a7c7250ac5109602985f108493f367e686e2a29b16a414b514b89ee3f72885c5a72215452639085790af613f42b15147889a438a65cd039197145162bd857f0152192423751438e4a159a8a0c57b0afe11a423380130b52105a388d0410e213ece2be857b1f6513762be857b09b93f763498fdca27f06cc2b244dd821613727d9c4011f6504861ba8120a27b15ec2bf913b8c7a119a218c05d08611c563ae8714903318c42e78818a0131b7c7e69008a273085c10a8278a03b019c80e513787a23f921c4c38906c944d61cb8296a267014c11f5115812a4452875c0950c6243aa897c5f70865446615d91188f2b20cc3ca5127898214f4893512d8dfa14ca893c5332247147c635511f8c7e198288cc1931f26089a87cc5b104a1429e324846c9a03412c1114cfd812a02d2666c563030615b25f6c63117cf19f432a4bcf812a18c422d435786ae094a5bfc4b308652d7e2cb82228f8f1b44853462b87a618aa2cdc10306320a0c113400d8f8e166c11087b50f8a1f5400647c7862a1f1c3ed87bb043d2026404840c8b2f3dbc3db400d862a0c4c2d1800d051108c669f823119c2174c01d84e52246174c89343118faa0c4a118c2311a7d0a0e3ea87b485030a043da8fa90b36165c18b87c304790a063e087d5225908c61418ce1224232bc118828109da3302140cd7703620f8c39283d6846308c486b8cfd05020cdc6804281889e0f941f38349179e2fb416f8b6c8463346c14d8be7089e0f8c1f38b7f16be0c4414085d300760fcc1078231046a43e25f3c3e307ca0f9c5f38bcf04fa2db2664c40d101a1efc113428582060a12663c5d3197300ec11342858d1a1322141cd33195e33848908d3f068a346c01d85d3223e1ee43bf87b50faa1f1489782830546435c65c4283850632e488c8ccd199218b42d485b90cb23e743848cc70dda1aea141c39922660a1414185a3001a0c62899c2c5089d44be01d85d3223e1ed43ea87c5089e03fc89782a307320c642d19131858a0a12897d0d71a1144b611e859f062d447622783e722394486890912aa23b0a7488e512b865e3382890d1210ba634fa894c6330ca9449e01d911fa23e3ea2892c023002a031240cc40d10321952890c3311982448469f90e5224a13ac6b75125889e00ec12d8fa922471ef4405840c8e4f1c9c33251218652349288fc259089d447616283e916b133361f183e71999446e13c8084a2330f8c1f3863f1999445e15f8222a22b147c22e4fa79f4e1952889c0b90a923e0285bc7ad109242da888c6830c2943b617082f717b13f8e2f68614950b0bbc1818a849a931a4c26f4cf98e1a43b2227ccf907ca0f9c22782711fc533a634a83268bd31754330444f99f217a42274cd186ea0dec5b345e984da433a227c44f0bd233a42e685cb19a133a66a485d319d1443e1d0839f1139443657a82eb15f5442e2d8865ca213177435d85b90cb9441e390865c8bd333e422785e907ca0f9c02d82550b4e44162d88660a20704fc85191019f0a058287dc5dd0e421aea676c03b19da3ea26bdc693021613e426f4ced8f6e1de486a4cd7a0ba3ea266acfa90f7a202c20445e98bd235ea666c09d053117a66668d3f1b0217a412b90ce8bd300ec2f490f10566088c3db87790cfe185421e8d528bd30f941f385e921f5333687883e719a23354676843d219e17b412b867f0c2a21ac3bf8ccd19ae18c460f8bdf05be1952666d0ff199a18cc1508654a1ff0f8c1f390fd8c9202a414c444f99f2113c1f383e50b4e43ee02d8254a1e71ed41104d698c6e116a227c74103a2010c2278417082635ec22685951ad21ae434184fb21e63f546bb50f98eea3eaa87bc8470a1543d628f8aec93f327e41b789faa1e71d240ec84f709f614da878c3e507ce43be301806704a93e7e31e8f9ea1db17441138fa71f0143ae3da87bd0f723dc43c6877f08b602d42508654886b017421a50e9812e18dc22e50e78bc613ec7a850e587c60f9408a869b064d438e02184128f8f000c00282890f8e0c62870cc3706ea2fba86bc3e307ce435a86fcb9506da2dd286ec3e307ce410a86dc093017143663c487b8a1af02741484f91806e04847c88fa8a1ab10f42f68616889f010c2278412a1a71a4c7e850d1826205ca867c3e507ce433602d824ca1970f7437987b0a19340e411150c58b6610cc86250c78432085c16a50c589b2146a861c037043d1ad62f18f688d471a8c35a8fda8db71afc36d50c18c7e197285fc1d50a7541fe35f813f0a152116020802c904f07ec068907f0b151cb60688845107e209c42a84790e5a42e2450c75d1141035e06a80d7005905fe2af87711f0505f60bf817d217b01bc034802ca1771dac85c419183da215442d87810f26064407650b983f612942c543558d8605141aa50b7827e1afc28448618ba6102a3f3c58b21621f9c43050b59ed600b418e836286430c841d64fa1813a08647d050b3813a032284fc375213d42c61ba813d0d820d526cfc2b90566367a6c9c2b90566364a857ce6b05623762856c15703cd42ae58d82190a7602940c382970b7600b27b1cf6321530acc1588dd6a14f055c28d50a583ee0592851c6bf0dbd428620d8f36a13f04f484c410f8226043c0f3509d8c1a110a84dc44d082142663b1903d83ee) (q (ReplayFast.packedGroup 6 0x4312678c277011133762fd843299931d4c3a5857d02aa1464030c06103cd294e52984a509462952529ca53094e3212124c24906c911ee069866f08f52bb617d83031709287e2f7823e8bb709d42ed48db8afe036c0f348d983ea0582116c21707fa180c116483791b2236c2e2454d8a9a385232cc6710b8918b63a28f748c230344250866b08f1161601d8cc888df027414b418b840a062c85e857b20e1108e43e884d0b09067e0f7819e880b0be41818a1e87eb11cc6314269887a403a059c83707ea074c0ed857b0afe1814059914b04d232cc6b984670062046429181b51af2065420290f51abe4514234913d1a1a02346c28211055a02e45768ae708461e1a202c57d15d509a605990e71af2454c6af914b1ae6147c2f1883704d2451c6b542698af615fc2398c5e816720dc1fa84ff0c0a32ec6a185cb0166119c3298cc5080a33c41348cb319ca36146b98d1f041a00ec346846f0f5e200c20444e39f6a357a237c62d0c6211bc6af426981660cc466240b39a86172c41b8cbb0cb200e4205880d0f7e02cc2718fb3065e18440808cdd044a09a41948d228c2319642e58a6e89c720dc0598d430cb232ec2e58a6f01f6138c08080ff1a31138e2be857b0d26138a059cd430cb220dc65d8d370ace172c01c840b100a1de4406878f1af2184434180b31ad634bc07a8cb30126025468691451abd02ce01c86831ad634bc07280f5196606540594d379a86196441b8cbb0b9600e420588050ef234dc308c4ff0c2218541be8d290672099c6724d379ae6350c08c8d370a0235e42bd867f1b0a343c89e8d5e9a6f20dc67d84190c0a34dc229805b0ea207942bc857f0cfe36142ee87210cba12f42d8863f00fa3de41284d378af215fc3418d31896e35aa697c5790afe12f2690c0371f263ea225cc0f5097132b61538cac997309b404246598cb2139465c46598cb213ac6a146598bc6139441b840f008611348018f51228234bc67285cd1abe32cc6b58d8508e619646904d2f8c0a04640f0873f03a61d3467d826d06720cbc0b986ef1a520dc61b183709a430afc5f64ce789d61032109c7d504261ebc18c862d2269336e5a88497168d335e2e68267197e334e8258fa8999f06b42b24ccb84de3fb2655c5b90b5619923ecc03b19ad1016662865308ce35fc2bd8cf1199633746558f9f0fb2452466d8cd319ce172c2738ccf0809345604e82949a2315f42bf84309a1f139c8914ccb999633143ec8d429997332c6bf85cd19ab00ec66a4cf189f21372665c2671afd177e2ef8f68997f1734133911088df15ec2bf809f08dd32ee21e8d42900317bc16283490479194e1a18cc485530aa40ccc1990171119e2338cc48acf13cc7ee446788ce0d0c67244ff8bde17b441b44c5857e0a9468844678ace44f46bf850f0f6e1de43dc877f04ce0ac42e68567228a15e42bf8467098a32ec66586330cfe2f9c30a8cbf087212da233cd7f0ca613fc26e850f0f721dfc3de880b056200cc2e6857b0afe4504233862d1f3a361c6ba8d4f09ce103227fc50f0f721dfc15885cd0af615fc233862d1f3a13943de880b0066173420684ff1a9d194e6bf84fd0a1e1ee43bf87bd0f1a0ac401985cd0af215ec2bf84690aca158c233808d031e1c2431680b101ca03a425e86531ad9159e6bf85790af620046628cf100664524158850f0f7a1e3427e85671ace159404a818f0171159e6bf85cd00660ac42878d5f0c62025427e85668a1f00cc2e682b10a1d1096239842499e320046628d0f229233c2689c7d5062933c61a18cf09a1f33144008d7f09fa32dc698867f0afa15ec15c8bb9177a130c5e0465990e23dc45e745678af215ec3de87b90f1a1dfc05c8659031e1c242b34d07835e15e42bd84fd2285341636087b09a0718fc14b4cff888235aa65bc4f509b92ba683384088a4715e42bd84fb229e44fa262c57d0afe17bc2f68cb71fd632f2211c4c508461dd2290c5230a42227241bc57d0afe33ec7f58d56903f016c043404b8096400a400c801198a1f646bc881f0e8e20dc5748cb99fba35ca574c4e7224d20de7ee80ab0e8e15e40e981db0af634ec28f912718fa152c2a68c8315da06e43918d4f17520d0c15f8cd2903f3f740558d591ac234e427388371ace15e40e981db0af631ac63685410a8631c440f8ae8906f3f746ac8d611a72139c69b8ba4903f1c8c0dc480190023312142c51f050920066bc8d7f09ca13fc27c88371972357c31b88011a76147c40f48018c6e172c01a840d100620347b887bf222a0d0c4008cdc9973340c6828d071a1e172c01a851f081a200c4198285066233fa41bc4f909fe13946898d21197234ec69c8d450a3e18c440fd115103e20dc14283311a2932e66bf8d2f19720d0c6734cb987e63f3c15f8cb89a5f0fcc7e788070efe20343c788031ee200d46bf85c91a5e357a69bc2bf0686336a697c0950c62445422e8d2f057e34c61a18cdc9a5f02548894d2d8e1a0b047c04d219afe359c6c38d751a9e147c2e58035081a200c419828506623482689c4f909fe13946bf8d130686334c6738cdd19b6172c01a840d199f147c4018833050a0cc46674d139afe139427f84f91a26350c01985cd081a32e62e68cb89a2700cc2e682bb218234b469b8d311a5e147c206880310660a141988d12a183177439190c0a2ab1df420351538af6) (ReplayFast.packedGroup 6 0x3e2840cc1f05be2f7a72cc053143d31661d98c11154207d40b2879f0ff621ec8488c589c5345cc7294a4d9c520a8472c44bd9f0612f251bca4d05f20bec51b4e2194c20bdc61b40c1a18200f406090c10ea61d4401e8777210136666c78f9f087a456c15c8d969b1f366415c8e58941b388415c8d8e9097283442582f905f6282a8bac1e701ba03126cdce610572366a5eac2f905c62f528b9c2a11c4d38be717917185f20b8c5e942dd85ba0be417182f5162145be8b782f905ea2c828b7cb3705e23042717cbdd05be304258ace2f1cd50b7616e8b2f05be2c528b6c06704a1336e66d8b3686b3018c1ac516b9a2a3e1a897c2cd1f0f39a41508e2c9c631b047c38f929b4338c414f8da09c5f0a847175115818a43b606e91149b230ae41508d90a107398471582b9059a34546cd4f1b94aa0bdc613849f186938ae73082a11c5538de52a82f70936309a5ecc1d7225e0b4a192c32503ba420a192c7530ea21d2c0f3832506cd293652682f7182128a68768a4505be28a216ec2f105ba2f62506ce3710962832439c6790ea61d4421b8fb1003621ca708c67f1e35383e7088e0ea2d319e425b51679e8219fc7a140e18cf20382708c6830d023862707ce110cfe383a8b2c73d0e961bba43cc8791759458e009801b010d458673382611c39457e02d805906cd456e7358e59087a394a060c1a50181332609e903c90e7019481d887305a5038666e842f00360384664903b074a0b4a44fc7530ea2006c44f915b07550d661ac82529cbf457c3408e5ea2bf39ac3418e60a2bb05ac28c447f88fe019c219515b874a40ea576c2070b2928565768a149cbf19fc72f50c180264302893c32d06c521e643c85d7224d456620d9055171929c6507807914ea0bb45385157973e2e14176836f16b6090c5b4513fa27e2e528a7cb9f06f62e128a5cb8716bb0bb45ae514995da29dc03c8a1496cb2e54176836d16ca090c5ba514786de29ca8a1d00f228301e4541513f85da2d92409c8130b1544d619b82549f2b07d47ca5127a24e399a897c3a5014a40ea893c67f1cd121e643c8baca24707d48245119895e165288bc1dd0292445604e82d2a227073c0d490f581160b4a4faca75060627d257ad0f505da0bfc57a50f595f60ba45ac509383fa4122848c3d301913ffe06d867a9f5f3ffc7d784c6a0931dac82484c6a0f72e141768b5aa01f2e54511c3031445283e50782ef05da284a507cb590606283a721c1b1018d095612a8e429f9b3f342c5438984860e2243cc22b10f1391607a8d959b2a285a721c5e50bae399a05dc6c10dc502de05d8003016d3906225805d225d38de17b82f3165d36561818b869a8b351450982ff140d21e643c8b869a8b0c041818afa95ff2bfc5c34b3183020eb257fcbad10f30bfc57f43f58ec21b0434286e3110e21e21d5c0d905a50d5e42d88650d0909562d4860506ae0fd433f8255056e0a842f28d951c6e389404e826b052a0b3413c8b3e84ab19fc3028b930bca2cc471b8d4504f2016c2d387450d6e0eac5e4900f04aa0f141669091159535162f2873d17262cc471b87450ea22c2c1308e1b11260eae2d486b7201e0c6c1d54b318bca18141358b0b04f21ac45e3836f06f62a045b98079048628841758b62961f2d4c17c8b3087eb179473443578b521d4c587867f21260adc15083571b2a389404e82950cf2195c721907b1a8a39141fa8e4086af08ac1ab4b0f961e0d5a860c01b01052c3e1158e68875f0ebc848818901910d5e1ab867f21810d5e2f28357161e1a0c59f43579c9209847108e351c620a741ab4b0f8bca39847248b0f1b2a0a74718809d20f52c3e35b8b0ea0f703d4829c03d01892c3e2f28e490e8a2c3c829907b15f2434e19483aca18b1a0c860cb3f175a42be1788c1ea12719fc5d6507d827e40f2829cb0f20f62be40c09052a0f70ee457d507180ba10ca833c5ef08821854433886d0f82202c00384089fbb1f5418c4357a0ce1aa41ab4d959b2a0adc15a8da09b2b365415c8e489f1b11fc7c64e358b52169c7ee43578b52169c02d902706ae0b341d58e351c620e645c0860b1705419e2d485a700b6409c1ab82cd075638d4718900f07320bfc5bc5053961e2adc1e28afaa09f0bf45c9500f97922e041dc8b929fbb0b34128801b05290eae3a283ab075a0b3405282949f9f084c4014e9b9d360adc14e8eb49d373c041508e9a891f3ec4247459b8d1a166a7dac1f7209d108e29f84229a5b173c696480184c22002154c0930551339e01c8ce69f6700cc88c4be78b922f9a396c49b0e59209e24f882699db172c6764f9f9b3e42ba7cec75d20f93e4e0f990529127433c44945858ba616127c0c033222d09a62e582689ed300d42064f518b9e3e025f6c5c917d9161e2b885869aeb1d8c4444d3b8ba635d2124c2ad1a75054e0a982488713052c1c448538406424a108c21110a5131e3b584c68bb701042ed4d8789f2434a2adc57b0ab535d601d84089adb3acc1628e829acf072c0eb80f89ac317b42f78e7e9ab3356416f82e51201356648682dd1261353e2e984ed0b0935162d785ad0b4e00f402e80c9018a10dc07980ef0f4d34ee0498633050d004604e805700b6004469cd03b052134de368907a8beb17cc2fa875486a71b041a94d2f813a02647bc4d238406163a68cc5b50b5a1882686c01d02a2)))) (q (q (ReplayFast.packedGroup 6 0x2892438c5ef0872001c66b444d8872171c7c6844d1b9221c46698fe29b470b345124d618022015c3c88bac977b05947c286de96bf1dfc3bc86150b3a1952438c03b0066370a30dc01100ae186c33c8a250cf21e44412ca2116c60bac5c9461b8022015c10e8f630c351a2e86085971f51186e25d861a86cb055c1b2461b8022388c02b8791104a186c5e38a21173a2ed424d85a90b4e19ec16182570b8e1d2c13b827120e221c43458f810f6a1ee43e087cf1ce20c1c1bd836f15020e245b9468b84ae37143458da290e33a14797868b8d164302412c4bb0022388c02b8da70f2228845ce8bb5093616a42d3867b0586095c10e85c70e9641c45af827906d2372c7c087b50f8a1f04438882502d614645de841b1e5520965108b9d093635843348a81104a396474048258936034473f882508f12d7e2d39071173a16a433d82c304ae171c166824304de2dcc6dd8f810f6a1ee43db87c50f821f3c3bc824910e20c1c7488b5f1d5536ee6e28dcd087a178c6dd4da78f2228845ce8bb5093612ec7a14825847a20943cf8f9296bf0dbc2f6861295db37643418dce90ff165c86048718b52169c33d907105863cb41248eb3059a430474148698ec222223c8d0a91b291dde01d8fa8847f369c11f8dc68d171f0487945d99b5208fc6e444bd8fea21fa11fc41f083a08fa168c68b0f5d09561818a1684232e241818a1883f30c0c5c48b8d083618420b8ca7721622da202bc0110e7a015c15782b30536289433c8171007a031c062809d1d42390c0d484bd1d6a164c78d417180ae01b617c82fb1471015e711805700da2eb202cc63300b21952036ce45141e01fc01e861d018a43b4137806d1db9030601d8e3880db283c121904f13ea0dd4358900e80b321c443a87c50f7e21a4111405780b2289433c84bb0b5a0044711805903f2087451282af05660a6c02b908300da0b4433c8a371c6e05c202bc6790ea21cf413780c1092a2924576805683f301645128679146e004414d82b3055e388c10e85ad05f20bec51d84990182420c03682d1097605c601e87530ea23c0475a809d059e1ddc7b940c18cf216b42d487530ea209bc060806d02e205ac16881e709760b3c75a40c18ea2030402b8f0104aa3a8202cc0ab1c46004410e86690e9601645c98a21173a0bac0fc8b630cf22ed4068849b01da1e4441184790832106c5de821120aa420a108c679176a2e7451080d1093619a40fc80ab01da1e44411847908362ef420c874b22ba09bc33c8bb5173a2884068849b03f202ac076879310b61d4402b90bb178501667118011043a1d2c5078a150cf20164841806d19ba0e2425d821085a300f404d8ff52115084650786791e760b0c01e80ab04ae08742e3873d209e084413c85d90c36403c3b082d11da60dbc7678e7100762d7a769ca1317120344769859517213b4e0fd858b1eda03b2738ce711da643062f8913285a3073c0ff90f48423413c1388edd141e0b44166806d0cf23cec161803d04ae16b42e387530d62088480787b50c120dbc3e28f2d1d662e2420d8211171a422c0ff87a6a10700f404182450bae09e202cca0f0cf212ec8414057807a020c860805700b2422c81d82032129420e13b8a15141e19e479d9083072a432680790af8c123d02841c26f141e00f43a280c10106430402b908b207606048694f3b894e126450c42118422023404f82870c663cea827cb67060628427ffc7cd0f6e088a76fc1ef078a21ea71fc2dd15ea2c2a71cd0c91a7538d601980b721b2088a711caff1b330c946c6d0af1a8b2bfc1928b3e962b0be48ad41bf81ea16520b3c4950b29058e0b381bf02c5070e6c5867f1b1906760e1819c949b212c6a28b0b209e288243cd16d00ce19e466e4255a18212fc33c82948023004443c825504563d8a514ca9b18160dec623489f8b52169c7e58ffe84ab175c12a80f5002201e4035807d10f244d411585a90b4e09e472f908322d609e433c8243059a10cc58a889f149a10fc6088bf706da2a8212ac25510f244d4008822b007a16b43a98751144a28a430e827101822f64889911722e9363e17c82fb147928a6512912f04f1283617c82fb148d227e71f82a11c4521ce0c28f64909f00f488a4011a26a21e400885d705ba0b0c42585c70bca36447cf8a291c6a09ac50685ef109e3e346c78053143e1f0443385e31f3e366430a82f91645213e06c8e5f01f208144278b18864b0be417a8b228023175c12a8879226a227c01e85ad0b521d4c3a8884b05ba03d407780f31cbe004443983ab17b211bc04e81e7064a052458c8e1f84d6097c70f48739cbe212c2d48e3521062c542f18e29088245bc03d837d0d622c3a008c2c3007a16b42e385a70ea61d4471f8e3d0542388c71a809d00222f6470d802d03ce09842f781470cce021c43984391c72185402988670f82287a44fc84b01e603bc07a82dd0bce00f42d685a70ea61d4476f83ab17b2227c04e81e70292199c043887308a53b7e42580f505ba19e43a5873d0656179c01e87450ea2224c02d902d1f46021c7f584529b271d947ca4a299b2638fa512ca2905f20bec1718a249dbb3d7c76f867f1db9456e592849d16590df68ad82f106fa2a5a8adca6d06f62cba848c06304a52c665368b2f06da2c626d0c46f013a0f3c0644b0f961e0bc417a8c369b2336446d04fff9ffe) (q (ReplayFast.packedGroup 6 0x448c0b8909f076a04e431a8be90402425225ec54f078a3eba24cc4990ec2182434284bd1efd08fe0fb823e80231774008489f86de02ea445ca25141d21fe03e8b9690e312645d1486982a21382432ceab087a3a8a3fac61d16c22e6c33c849917651876251861c8f230da43c882788fcf0f14824467b827e19ea3e6c31b226d1e8e51882f717dd1a2e3b59001098d186e3b1861a8cf7106c35f850a8c6b2a2c6018adb0782448a30dc1f70fcd171e3b3858a866b1d9c2c141c7838e11e2182c60910d1070e5128a0f104904ee71f82dd15ea2e4c1728b6280af182411f401180ae16bc00890a90275015e2eb85a70b5e015c711807d060a19e483880d900e201e40e1801102760a6c159821d0b5a16a43a9875101ea03cc2e382cd013a11bc13c8f65030a0da40f386670c360cd417c8a8e8c370acc30d8aad1562106c79c8f2f0882178c789461b85f22a4c54a849908363cba2e3cebb1d5e3ad4341843f15410d4624b9092838716bc711805700fa070a19ac0710b5e16b42d487530e8a1d44079809d08de3d940c281e70272043462c83ac83870c142d780111c46015c09d82b30562070c6eb826f075601c406c85af0b5a16a43a987450ea203cc04e846f1eca06140f3810d075a16a46d041c38b5e015c0e1801102760a6c159821d1c46169c182867920e2175c13c82cd048636b474b8ebb1d5e03d475a843f18220db45fb43058b5e004409d82b105360acc6eb85a91a2a3ae20e1ce2306a20e4431a835102760b8c2d7801105620acc1578e2304ae015c2d685c70b4e09dc3d3806b060a19e406c83ab20e2070c079861b0cf600dc3418fa91d1a21fc79c41c39b5236e46e483352182070c3e080371f5519ee2d685c701ea03cc30d8e851e5e00dc345430582760be417185af00220ac414d82b300ae16a42d3867b060a1e8c5eb84b31e891e9e1378e22874f0e9c0f3463586a2388c1c883510b5e004409d86351c451e8e24a868315da345475d463583ee1d9c1b482f905660b4431a858b10b21e7c852813d07062fac3048bf08db730c43048c0e8c6b07dc33482d1047d0d46358813b0b5e004414d82b3043a015c71183510bae09e431a82cd1b5a3aec07a86831d6918d639e82f905c616a42d3867b17ae17662598fa4883b03d46eb43578d820dd4371435185360acc10e866903ee0b4411f860504f20c141668dad01ea3ad2182c2f905c638bc3048bda85a30be4251849d22e219e4606423f8ece0d5c2c5413b8b5e015c711807d027505c63b5903c827704ec5d641638222079a09dc5af00ae388c0b8813b02c61da41c8807914ee0da45cf838316d21b0409e81f51779058e5c2813b9c4605c40b183910275058e0b1849916ba19e45d1413b8b5e015c0088e2302e2058c3b482ed07b601e409d91430f4601e42e386690aee1824464836904ae08341c1822114e61ed436087c10dc62234441888b0fea1f843d8886508861a14860841d0c5e0b441a8413b8b5e015c0088e2302e2058c11f820905da09bc13b836904ae171c182838304421ed43e083ab01b21da4038806b04ae16bc2d6874502762dd409e8f9507661adc5e583c507722b345c1828b03020c847b2413b83ea1da42d785ad0ea61d443048f8b02761adc2ec8165027204f40f38b77014a0f145b787a7157d17663d0888d0dc904ee3a987511b2604e409e813b03ce08ec5ec8e78860b058c2d780570022388c0b8823f041216a42d3873d10e108fe1c8823f0cf20c1424c84a317650c1603c876905da0da4182914314fe18240fe8fcd0d820e0c53943058ed209bc13b836903ea0c145e2860907062dc4360813d1f1111367c28164860b1da41b482570b8e3ed42228037027a04ec11187b50f8208ec744860907062dd211fc2ed14e244fc5b084a3213e0e0c5aa41638b5e388c0b8826f04ee0da402b807900d6095c0088163071629d45b3813d088a2e44104823f0c6a1a0c226423f81ca16b42e385a7058619e406c83ab060a41c45c487cb0f9a1f043db8223006e00cc30d823f0cfe176230dc7530ea203d47d08e0e889b16bc02b82090b52169c33d8b590c6a12cc33f889f1d0a34541628eb4888b1d9c251903c82c705c42d78e2304de09dc1b4805700f2039412b80110b8e29d45ca8609089a2e4431a82c30cf20c145c487cd09321edc111803b006e111430d81628c6b16bc02b82090b52169c33d8b590966227c68a8d6d0d023a341628eba889b128c84f844c82e31ac42d780571c4601e407282570022087433485d704f208bc36d915714ee2e145cf8edd03ea0f6c176876901ea2d6c5b282cd048619fc5b481711a5636d474b86c10fc21f8c28787f70f661ed41f7863507421f147ec46db8db611f25b2c5a90b8e3ba46d98f8100661ed43de87c50f1a092467e8e951db20b3483246db8b5e388c008821d0bae09e439e805700f216a42d3879114ea2e5436d837504122d9c12188718cf612cc2ca47918f2229c48a18243228d1b6e53a8b91172a07dc1ba8767094618245b3858b10b22044443844308321b6c69b8b8c902f127484f47a394e219e453d479186f62d9230ec49d173219e483d461b8f46205a226c38316cd015e7118011043a015c30d861d1ac236b42268da304f1113615982b104ae1e4410e861d1f3e11346e784390b8e09bc6d485ef0c2a219c3e088710586) (ReplayFast.packedGroup 6 0x582267c5f30c4511fe2f9862081c303848a5444d8ece152c10886e10e6219fc387441f85da2af2202c6390cc10fd633a865887bf07e47ed42118eb21b7a0fcc74b02e903860708bac81db006401380c881c303b407080110ce6224c33b86a1127a17120dec7530ea2041409b40ed81c219cc33b80110d4222aa070c01115fe03b46ca8211175e07e439e867700fa1884104889310fe06f4304876101c10e56121819198060d82070c6770cf21cf43a58b87174624f4562837b1fb61a8c0c88bb1174e0f1426785950a263c2423f80e084232ebc57f8d9500fa0e548a4876100fa19e43a58b8714f22e8c1c48bdb16d62e9c360888d04210e563b0867700222bfc0768d9500fa19cc33c86690e960e541ef860910e22e1c5d183db03ea0dec2bb8191174e03f45b583f50d8204f41088883111e1f843d887ff06a60fbc187839d0e162df41958bb087bf01f4449914f12723f6c1ef900b17410f7e33c8b990aee1d843a286690e9605d45b486c1027a1b7c44187e121960d4c5bd830f03020f3c1d6439580222bfc6ca807d072a2e945c3837b0c121d8433986770cf21d2c5c38ba3158a064408e8ba701fa2dac09e82111f0a23621cacaff10fe36521c5c6790e963f6c6868f648657060489b41918dc619ea0bac3830321057e44390a281db2bfc008817501da2e44202815f0cee19cc350894682bf057c03c8a7e82bf2f14304867708721da433c86730e9607d41bd815f01fa3e2c5dd415f86f607d43b48b71027a113410840ed81da2bfc0af81f980f229e20c8c2430a49057e3a580110cf219dc3398175058610e43fa80ed1126057c0fb85c710b2210c57f81910d4224fc2e2903108020ff441f419181b21d2c0c888930d423f6a0c8c0271256090c1c5903b06360d820afc0ed0ece0b0c0ba84390fea2bfc33986770cf200443a5815f03fa171c42c8811110e06440fc8211228507e65398439071203f453d8a8314fa18247bf4191858605d421c87f502be1d9c0fc861d19920642108c609113d07e600886790cee19cc0ba815f058610e43fa81590c422bfc3a5824301fa41c40fc8bb7177e1e8420d836907d21e4477b832b06c107e60fe85c710b2221c304837b0dc106460fe85c710b2221c30e8b750c121b820afc0ed15fe057c03c8a7482bf00445ca8679171219dc0ba843905861fd457f86730e9607dc1798859108619ec5c680fd0c3a303207ec24302ae41c41b38a190f8d03b600886770ce622ac33c817508720b0c3fa8aff0e9603b418181fd0b8e2164421839501fa28440af893513e9057e33c80ed02ea0b0c21c87f50e9619dc57f84bf002219cc455839501fa413c1b683911db503f6121838b0a4903b633c82110ece15c4161817508721fd457f86690e9624bc4998a1303f6034485c882710b2215442d879f10461e4c0fc8611083e0e545b289f501da025450a904f07be04f43c0815f01fa064401887750f0e02e250ac24307160d921cac67902ea004433b8439097e0b0c3fa8621219105d60ba8b9b172233f420242cf848628720bacaff00220b3c0ba839500f219cc33b86a1118d0e5650a89f5072a2fa20bac2cf18b205d453b8aff0586334a53bc175170e29dc0fe85c710b21d9c57f9141110e34ae360836f0dbd29de3a58aff1a5629dc1c48b689a5705d467ec07d15fd29ce03c8a728a4b0c7c1b0417595fe19e43a5900f042227d41c4904f0d8212743b3817503fa0dbc2e38859110e1b7a0bac3df093a1d9c2b887450cd2284c5c681fb01a2209c0a285c708aa216442a88430f621e0428481750a4a130429d8b8e99a701f43fa4c59859e316457f807d22913166339867700221d2c4fa88ab126b1a4c7e948ab91560c0c49889350b89055628b851302aa10ca167caff059e004462c88930ce619dc5fb89390d421712668c40107fa144a62ccaff142a2fde1c88be88c3b334486f42cf859e2fdc5b4861d213e2e7a5fbc67915fe0b3c03e8bf6981b02ec5b34bf7a01e084440b904e859f2bfc12180110e962fdc834836104320b3c601c31f06363f6c013903a97ef0e0c57f4a1d82ae0d9c7cb8a198436100434d85c494232864508903114392fa639e874b129b187c37748c7918e232c2e24949929a253c2e2493f927e25042e24947928e25242e24bdb8cee19e43a58bd9a0e241525e5c04101952ef618f8362976700f40434a89863e40b24a1c1f7023a404c544483f8a26250a371c6bf107e220c3714b838c12183c58548938432085c1d5472b8e8a1d4439e88930dcb458413382591d111b86372872b0dc122ae45588a90b892dde008866096df133c7cb4b5596aa38aa5b2c41922b12236446841b028a43da434c51910d2144a5b0cf411e2e10f47954b5b8a76075428d4b5585662d52505ca0b1f0d2d661598e5c919305144644b559d6a0a6c7304b118786424a57ac37b2245232620d86c31191282e14d82b31d7128266d68d90940f440436f42f38ec6162a173c2e7140e282416f8a0a85cf2bd417982fd05ce2d6257ad10d05ee0b845884adb86363e8a38ad0610e292ac60a28508952b43b481d4a938a862c1a3d0cbc5177e1d9c83e43f58c120fd202bc4a300ad02ee09e8761213e429434187a1111a02ea547ca6d15020bc454b4a7193fe0bdc54b48c9a07e11e2342c37b06da301231ac2af056a36720b8c37b02b2))) (q (ReplayFast.packedGroup 6 0x145a1efd1670d061a047a6415382a642d21e0ce8b058a3ae21cac5fb085d0e2e01d88188707307c60e849d18290df624b8994864b190423541c78ea61d44036c09b0132079a02bc057064a212c0704057864a01b407080110e7a081402b82f105f201ec034837d0cf203644498cdd0f423f6c0e380f907062d2c2ca82f105f219e45a38b370836336c795438380f608143a9874b0fda343404d90bc838f0044070806f102d06fe35f841b038e142a02bc06d040a0c9407080110e7a015c7d6806f00d2032c1be867917b633742678b0f037e03848b78011080a3e7c1c5860f165d015e036807b00220c941c184cf01c20bd4036806f01960df433c80d911262c3c3d0916f164a2cb430480570c9a0acc6cf80f51cbd015e10287530cd2015c24c81f116522ae40be87ec87170bd48b78b251652182420d8e5705663ce21c4c64305290e0e036832501c2004403780cb06fa224c3d08fdb0e9601b41928b2f0022133c370872a86fb04ec192c06d00fe03841be82f9064a0bdc530874b00da28941c48a3106de19e452b8677146e0e3c5ec8a5d085e106c76a437d80da01fc192806d01c20df4506874b144a0bec33c8a3b0cee004451b847f17b2182451f842f21410df6036874b01c20c9451283890f4601fc5228a250cf2309c06886770cd21d2c51b8bd909362324617432580f201b205dc2b31d4101b6070806d05be02ec60f431f863644dc0ea836285e7008c09b42cf83ae0ec20b8c37502e101b605d806d17bd08460e68610837b1bcc1de8f9c82bf0dec35140fd8a8605e444b40bb80da2f54070406d80da2aa407e806d80da004405d815f11261a944db8fda82eb0f0408e854702c1057e0368c89002203840368c1f05e22cfc645837b0eca07d433986770e960f0c43d87fb110e084485186c117f60b3c63b40bb80da038405d82f714a902ee60f806d8e7a057c03680bb0412220407082f91842004407082f505f2057c03680bb080a05d423f900b01c219cc0088405064a036417c85f3182e06f407082f9056e0acc15c82a10cfe2b7c08e8dfd1bbe362c6f580471b4106f656f8c0b023a182470c41758412036425a807d20422ae45938073037a04740ba40bb81c20be405d8c1c83f30044202415f81c20be461180e105f23084008806d01c20bd417c85250c9e07e423f815e83f301f4591415f82be302a036c06d01c1064617c8a3882eb12d403e84cf1c1d05c63ac81eb023a19ea0afc6091e9902ee07080bb02be2ad417c8a9882bf02ec008815f0cf203843b1817115422ab454b849705e207f4536858b10b2221c0ba8d2b151505d647088e307bd05c605d80fd81c20be454840bb8022057c33b867901c21d2c0fb80bb1fbe03f44f789f118ae325c7ed8c37161e1dac2c58859108607e460290310f52328a07ec15f0cf202ec7ef81f7002219dc070874b05f21d9c0b8898d0fea28346098c2901b2162c42c884301fa2fc48188c3120e20e2c28c81cd05e603e4876809d080a09b45aa40fd8cf23f7c33986770e960e5407e836920fa30c20b8cb0f01c102ee0af867901c205d405d819102e23114168c49718c505c606c87510b0205c20c8c2d102ea00440c842d1817605d406c815f0b0219e40708751063e0b440b8431fa2de160466d849705e2309a168c01102ea224c07087a11fb6057c05d837d097e03643a5831f05a2457c1008087007a03e20b8c171213e2fba168c76305a20bc41c18af485a32b843539011185502ee0ba801102be11fc07082f905a20c9425f80bb06d20dd41ca90af17d502ee25f801101c2057c19282d105f211fc33986770cf21d2c36d90af01751b6e07e90991e8204fc36d4395912603643a58394817702ec5f547a98d26055225fc15f05e716048b4417583ee00440af847f0b0219e4070874b149212fc17988590f3e212c51b87e1215e05d43d183751f26209c522415f82be1ea4070807d1b19205e06580f5080a3d8a226c2a11c490e0e1e08aba82bf03840af87a900fa2c3a191c3cf0645057e3d480e105ea057c17c807d14d5057e0af80e105f20bd43d4867900fa0e0a191c32316610e0e5928817162d057e07082f905ea0e0c3a5815f02ea29aa0afc76701c20be417a83830b0215c433c87450cd21d2c0fb8175063e2c54179885502be0da41b08bbd1f460b340ea8b2907621afc58e90cb1045057e0fb858101c20bd433c874b02ea2c54179885710c62164443876705f2057c5948b6f164e1134411c6a51665057e0fb82f302be21623d4c0e11046388441180e114e21ea441185810cf203843d18f1b213d209e58886a514c5208e0708a0d01c20bec17c87a90cf227ec516881714751ea63a58a4d02ea0e0e3d4807d0fc1064644980d90e96090c1c181908feb263c17c89f08fc3038400887f51fb61f8407047f58fea22fc17b89888feb0be417d88b08fc31f844c582f711811f8617c82fb11651ea60708011149a224c7ed87a18f42262c17889228f430bd417c890e8f27229c17d89228f23086410b821b210d0d4e1a987e111061b7a398c8290ff91c2e03e813a8dc7007c21946e1870a2a220b0c1eb02c20fba351c11d03ea0f142a8887b02c31fec3fe879f0f52058233dc13d0d82281a32cc1cd0a2d03860708bac8c23077407c45f3841201c40de45258c72197a0cec181079e0c6c1d64161833a) (q (ReplayFast.packedGroup 6 0x342c68a8cb0885b1d2c668867109ca21a4213842d09061b242f18415002e17ea364c5730d920fd42f285dd0bae360c543881b1132314253bc457092a12442138af48d9315cc2b88495002e276c7d28595040e020a22fc3ff0bba117a22bc49508ae1244213882f0d91264e51d869314ed1b2624a84910856109c7ba846107fe15bc2b889b5132617143648a778d1e077c28b49938ae2264a4dac3ff0d2614ac2e2858d136120be2f18d410bba360c2eb8a85188a19f46be44578ae212544da882f0bc6175c22b852b0906163459784531885226633e8d4a905f12544da86930e96334433886751132171222bc5e30bca175c22b8d4110372a1440d8a771ac6336433e882e90373dc4401881b105a2a2c69d8cea88af175c2ee85e50bc635946a68d8919de110422b49b58e962c4c28b84830c5922662b88495113207342ca89b091331d2c2b88899132712544d889b513263e9425388b68d931c043aa8f750d9211842e24b3d9c822cba59dc55321122ce60e6858e94631cf439d8a30966f16cc2db842b0d312cd62ba8c7a966715d46344b318ae215dc630469987ea122c248846103ba1a642e24b2f9a8210ec6aa4b238bee10d2316c1d503ba18b429d4b21a17e145a58ac1d7090a14ea589c5150a2607743a5849088ff11fc6be4b1186ea38c232cca010d8a1962587c5770ae6317a57fc5750ae631ca52dc5750ae630b47d28a5b0606327257acaad092a15cc7d28a51988229442538c7e957b15cc55e8c410aee15cc2538c5f01b6294255ec57318fd2ab62b88aa18ae631f254cc48b091a1d2c383c1dd0a351c16245848d0e8a41b229ac5330a6a1d14837418d831a1c1a351c6a309151c0638087050b892a462ba857118e926663a584830a350bce00982f2902f205c4cc46378aee15d42b88c93191e1dc42c6445f8c7a171204bc5770ae6025c31b845e90570b0c87744ab8aae348a22bc5770ae615c434184ab105620c47b8886d08ae167465f4a8b8aee15c433e84aa88b315dc2b9845889eb13d47e84a89854e331a543cd41150b11046be4a8381e6236a53fc09f0059204e04d806d1f3203cc4094a7d813a00b22f3c5e7082529ee2bb8575166a2ce42138b3a94ef15dc2b9863108ad116604a845894e7042c0164a718d8a3f4a417c5770ae220ba530c68d062d1626273858482db05b4831421f8ece1622006c25b0692087c00687b50b46344a345c1fd0d152976020805b1971296634e86a907e9295e1f286c70ea928fe05490a680cf019c51f4a49840e163a523c017004a0312521c5bb0b5a199251fc60308651a6636685188d2f1a6434b8754905f34ec41784aa947b3ffc183482f905e201a51dc6910d1e1d5251ccd291a4a079a51bc393071e18a2519c38d205128c6213889903ba1242516c6c50a3128ae2d885b909c2007421945f58bea18821cad01d05b219e41ca4a27a18e00b4803805b05b1287612c82651ce9286e10b82da942b380c79984ed1e1d284e50a8a1306060bdc5dc4a15942a28f250cca6105ee2f1a50aca5905f2286a509cb8b1b1e30aa49ccb95141a30da371c5b70dc524de49b8939005928466748344810b01740424a078c76197a059c0b31afd28161038a018ee216524fdc5d309d604047c849f98bee112c31248b389da13ac6e945fb87fa17ea420c53f108120662e988b283e707cc40c4881840e22024fbc5d11f011c0e3b88fbc8dc31b2c37043238e060c8a1b2c6d106c921e6301916c8a4315cc29045fd8bfa21e24fac21121a117ee2fd85c4939b005400e808687070e0c1788934931f275c4f084c3139922365b082d1931e3d5c16842e99e1239dc12e8e4685cb22341748bdd05ca3042174c2e905fe2f4a4c7cf571909262e21d84411df1255e3a2874b0a36075429b49478ba6335249ac935167d093e2fe824e82c304740b0493f95f62c341b78af6926b2cf424e8b389267025c6b4492fa072331a487cdb71c8e0a9474e49058d5a015a46cccc70ba600ec82e437386f20dcc5b348c9820213ac53748b38b9e172c73548ab8b9a17442e98f26913f2c7c1db8aba912f225c44f898b05d2255a44fc2ff05ca258244bc923120a0bb4487488d96262c841768b36902f26c425189b4871317242e78f22859b0b341c4469b8d36205a443cd9b0566373c1588d9a8c3b187453a4883842a08a401648738c3a451c5414871802e00940644863845619822a6c11d0a99216e8448568897f061c25f4857840e446241fc5571f05209e02982409047154480b481983ea07ac502458b83fa162a387c8630e1d205e08a84e0902700f404147f58fea27e41bd837514591fd65238a0106da28ca3f0c4a917be0bac60f47a98f521fd418187e08f531ea452f47f5986a0bac5f147a38f461fd461b82eb17c91fd65158fe68f471e8c53047b18f622a144fd82ed13ed1f861778bd68f632a5c4ff82eb150d1ea651382ed14851e8e5158a468ea7005c01280c287971c341e5472b9e2e3d0c72e85cf01811b6e3418d7486fb26cc1be89a28d471d143a58b5a8d0b3b54772843d1da1193e1ce87b08c871c8488446418bba1972308c18910e517ce10480db096603e21f7c76907dd110e40984428a1700ec01b8dfe89b71d941f744d38d721a9426d44d18bf610da25fc4bf0a75133e06d848c897f14e4269856c89331a14870442f89a2) (ReplayFast.packedGroup 6 0x29fa0afc02f167a2a1a04bcb31005f00bc22b809702da1254518815f0ae2310a017c0970e7605b466884951462057c0b8802f0e7a15c459b88170b8a11847ba80db0f5505b6548815f82e2025c3b78771005e1ccc0e0872f0aea12540b681cd18ee306463d83f50a7a154c2ab86bb18d22bac2f185d708ae057c1e28c3f0857104c229837900fe29ea1fac73303821cbc2ba84951492348c5528aeb06f60f141b2c6810e22136a0e6c16d012e1dc42ba8c7882db05c404b876f0ee200bc39d8495167628c435d8457188e00bc04b876f0ee212540b8873b16761aec22b8a310e6607140e0872f02da0d9469181cc86cb115c39981c503821cbc2ab81cd95c6302c6248a9b091630f20b6c16d005e025c3b78771092a05c439d8b3b0d76115c518873303821cbc524853d0aae2b8c6058c49078a104a0b6c02f012e1dbc3b8849502e21cec59d86bb0cea334451887410ade0da40e6814d040e29247e9817309ae14bc0b680df0fd9073622b8a2882e32ab457f80970ae612540e68171146231420b8c0970ede05c436a802f0e76125421c84570d760d945978a87085618821b2c4f709f62ce428b41cd839a175c1fa41cd812e05c436a849514622af4216862107e905c60178097092a2ab40b88369039a1cec2b987711866329c22c8ab306da0ddc6008b4f06ca090c1768be088b305341038a4902e613d47e941cd8ae615d42b88c9b0ee2327a0b8c171012e15cc2b88ca50dd6349a0b8c0970ae61dc464041678412163a017c09702e21dbc3b8802f0d2a1cec399857303821cbc2ba8495039a32846168c9f02ce292429e845908260da41b7902d17fd11662b9857507660f141dc8af31eb63022209c7132082136a0b3c5750ae6327464f8c2d19421cd40e0872f02ce0fd430286dd111e1ffc43d83c507722bcc1918c0887eb1a0c6be41cd812e05c43b78771005e1a4c2d585b30e7a1cec24a83f5084e145c7cb8fd30c4207342c7853d0d4e104c2088a8688271cd439985730e5e314c6288c5517ea2a7c1ba86df1afa221433e870e82e315c4550802f82e2025c39c8693005e14dc0ea873b0aea15c428b8c7482e3025c24a87390d2600bc099c5370396163a017c6a7012e1c7401785b90b5619742ba8d830d0231da017c0970e3a1a4c2e085bf0b5616cc39e87390e7612541fa8427162a3dd423184111f2e3f4c28b8667005e1dc42ab8621150e30f42088a8702e100be208871d0ada063c01786930d2a1a1c2ba81331a3a35c46a08cc301fe13ac1fc879502450fd63838490812f125404b84590912104c1fa86930d1e120c54c842708fe18b428b447f8b5615cc2b785711932313c27d869f13262a1c302847e89070fd434984890ade12544c9848316250fd624484590ae212541fa85e30bae115c82f8c4287eb125424484870a1a116404b856f0ae20fd44e484cd1626109c40b450d88020ffc1fe86a287eb0fd459b86990e0217142308f7503c6206c3aa44878826122422c80970ae615bc2b8849513ba32644ed84f309f62c4c213842b189e2a1c22b83f50b8a121c3a1874f0d8a17d2243c51703ba077c7ba86450ea9115e2f18486882715c420984591541104e2448459012e15c424a84130a6a1c142008693099a1434213842b1392312c22b86c91ee9115e33885fb08ae121e2eb8a868827122422c80970ae2104c0eb84870d921d0c42985368827118424484590ae2125421684130e8a1a44248842713620ffc2b885c50bc6215a209c4950912116404b85710826109c248895710a7133463644138ade12244348495085a11841ff8459012e15c420985c50bc6214c636441388b2025c2b880170b5e2724209885290d31a4c29b81d503b2266451d4853891211642b78571092a133429b81d503b2266451d8491084e214c42bc5d7150e310a429c489092a1244213842d08c20ffc22c8571102e1712417c7010b8a118429c44899522116681a84590912154c57f448988b2025c599445988b2039481a8573092a16540e681cf202a12242a98a50891312542ca81cd039e405424480971879122624a8595040e116481a8097094e31bc2b9872f092a13cc27d85531f2e19645438aa719022fe43028b1088b340d42b9849508b213cc27d85531f2e2c4c2ca8fa5145e109c10389fd1482292c1b68a8719e2349a22cc097092a3e9452741678ae615d4616837b155d057e60c8c7b02be2a9204bc0971522025c24a81670b1a407c52d8857012e15d42aa8b35154a025c39981c503821cbc2ba8aeb08b20f141e38b8c82cf025c2728167082212544298733038a070439785750b2a163410385550912303c5728a9d189a122e1e2845889132cbc5918a8682cf2bfc04bc489155a025c0e781668913025c0e784950b2a12220b8cc4917e62a6c5718171188d122604b81e30ade122451d8571092a1b2440d848b07fe21a44d8882f0d3121a604b84890d9221a424a881b091611843668571136a178c2eb845290d3122424a80970d922c4c40dc7430a1a2c52364c0db03c607742b784950eaa1b2421385710f57294c62146c98a3614c42454489812e07743a584890a3119d62d785c10d7511662a887ab1045115e2f18415002e1712216c6750856124204bc5730aea125422b8a770ce219e421686870d2a1a4c58984831aba35c468e8103099620d440e809708b2))))) (q (q (q (ReplayFast.packedGroup 6 0x33840248d8121ba3424152800d1a7e010c0224049801e32bc19f8ce107c60f9c15f80491a120a44009804480930cfc670800f195e113c162885e801f003469f8049067e003c022c33719c2003469f844f03be078c3a081d103b20f943a78a3902e60d2412d84890bc62bdc35986ef0c3e1052007d0d71a120cfc14d8ce0801b003c6c0800d21ba34240228d3303be078c0e881d90672447451c4045867e0036670800f1b02003401d80451a360d0466080ff21ba342422781df03c607440ec8259058a0a041a4804f866e28e2006cce1008a346c01d85d3001e3604227822f07c60f9c699815d001a0aec05c82270f7a1e3440580931a1218fc14c8013011a006c2048365016a10e466080e50676013c88d40938576089c3da87d50f8a024c1cc82890b363eec2d18d6f1ab60c6434984f30a5603ec270400d99c2011468d8d33001e360401d8403089e077c0f181d103b20f9c006415d99c2011468d8d330076003c6c08403089e077c0f181d103b20f9c39080b9001b32bc118908d1a120e64151800d067628e205ccd7719c200ec2e9874903b20aec11385891a9e1ef46b78cc10f1a361c154853921fe3422028d0dd1a11013e2ea865c808b100c890400f8806003c8908d1a801f003c68480450f921f6c0278ce1067e34cc1cc844f03be078c0e881d906860ce46608a3901fe0d24189404f808a1f143da800f15123422022c00f1a120114670804f067e34ca027c633089e0aac1cc9130808b013c055800f1a12173c201821d00760a9c11882270f761fcc022818f035606b46998d7707320f2a022c00f1a120a9c2e7803b044e1ee43bf804f0156100c10e8231008a01447a88fe91ab5014615383411a660e64386859b1f7635dc6b78d5b0a56361a027c00f1a1232bc0288ce1055a00d42e7844f009e411a028ccaf006a003c6848051067e34cc0c9834319810146156844f21b61e1c027c7c5058a0922007c5cf07c607440ec83e721fa356c0078d330172013c86b8caf00a206ca05cc03521ae32ba027c00f1a660f9c1f190fd1ab6173c02790d7195e0146028834319c1014604a82c10c623e6c80d87b50f7a3dc43c6845d017214741df8d870b3635ba027c00f1a660f9c1f190fd1ab6330407f90d70c6232bc1608095032602e43c3878b0f1e3dc47c7887508ba048c7a88d2d0a3a1394384856b1aed003e1f383e321fa356c2e783f3089e083c1f290d7195e00d404a8341198203fc007850d0e4a35dc0ca84ed15a62b647b482351f91003e1f383e321fa356c22790d7195e0d04660800f1952077c0f183d903a207640c7833714720d24288804f057e0cfc670404f869203fc04a80350c62173c1f9820f01721e1c3c5878f0faa3dc43d787751f1e1fac43a831308ba2f3c37a868900a2013c119811f1ea205ec337815d08262272007c341198203fc86b8caf089e17c46a9800f047208dc288400f87ce0f8c87e8d5b012a00d431885cf07e6113c107800f101a20842068ce7081211745e784e51ade10e428e847114560a4a288c3e507ce2f32286c3e307ad13de2be904c882f13ec2f1841689eb144421b449989322ad2266c03f14e512e606c83ab1ef2079c33b909089572354469802c8923040c530448b9de23bb421f8eea891321cc30e4487970e2d745d644838432282449d40b7888202da058c033044e436405840b795d202da23fced11dc213ac6f8446b8b6a16b4311446185b204ea22cc5bd0b5e197222bc2191435058e7cb8f66829f0f940a78163085b1b1c1b1442ba0b206ca209c75f0eb20e021fac2350ee90d960188193017108ee2e88fa713ed07362f7861480170a043da800b0f8208ea0e2ce171e4a13ac7a541c1809a179a0b8c5790afe12e20afc75d0e2904ce43c80e300cd025e357869f0b8900be04b84950266057c01784610bc6163c2c681cb0ee20fd434984f70d7500be24a809702be12ac23081330bc600bc3998577038a070439785750aa60d946128af1039a104c103817086cb04cc2f1809702be154c20b8013005e12541b2859502e21cec39c85b90d2611ac5904365812e057c2a984950956118401787330aee07140e0872f040e115a099c13302bf00bc5874133892a025c01787330aee07140e0872f08c20d9409981cb040e057c1fa81cd099a11620afc097005e1ccc2bb81c503821cbc2a9845882670d9409985d7092a025c230815f005e1ccc2bb81c503821cbc2c78a010a7a154c60a8c671876319422c83c508550d9624a8097095610b20e6c495012e118401787330aee07140e0872f0aea309464a8aab078a122c64685530c6e0dec1b28c908267125404b84ab08c200bc3998577038a07043978575039a1a44349847f184a2bc42098553026511fe3478097092a2cec23f4413992a32342a8848b078a2aac5028c930dc2104c1b78bfc88ff1a3c3498691092a025c230802f0e6615dc0e281c10e5e145c7e981d50a6e155c22bc45915cd073624a85750e5e07040e285770e6600bc04b81cd08c2115c2668c5c88c31dbc2aa858c88af125439781c1038a15dc399802f012e05c4103845708b330546338aa30916316a22bc097040610b6017857715cd07360b88203040e072c0e683f50aa61aec32c8c8d184a3254555848b15e10fd629b87390b1907362aa865a82e316542c78a010e3a154c35d416d807a) (q (ReplayFast.packedGroup 6 0x9ac2e58439067e179475f819701fe39dc2f783490c2a219c43687c10faa202c400823d06263f1474e82c3072e410c785402f850209ac02a81d9076600bc07580b707fa017410a8041005a179415280ca81d70ff402e81d900aa0a04135802f016e0854020802d01f60fa408c85cb089210e42f2832f032e089407581931ff236bc2f783490c2a2d9c43383bb062103ae02e844903b20154140826b005e02dc1978215008217940cb822507fa00b407d83e908721b5407582b7056a0a7402b8dd7055236bc6d5834904722b5a075c5e50072172c36a8b6706ea29bc08f84e509d61e643cb87f10ef20f3430a87090bde1aec3498e86816f00e408c85cb089239741a280eb1b3a03a415a8193016d03ae10d80390b9610e402e83fd007a00b407d8115063a398c275840b101a20143ce8779024618540c785ef1c3a3d9c03e80c2805f0fa402a803905021b6436b826b0b96076421c808d0812200c40688050f8a1e0c3c787d30ef20a9c30a859d0bde17ac154809d01360aac01782ad19be38b470e829d0512046c186839f06fe03ac0ad8248855b0cbc2f281971cde39b41cc829d05110aa66ce82a91b490aae0ec84491cba3ac4197829d07523b141cc8b80855317940cb428188960a041978e66854f0ad41b242a580fa4492140c44b1d92112c1408e67067e3c22151c0e91ba90a06140844b0686399a149c28f1ef10a061d981d90892112c02e8345042a01042f28197044a0fa4744834917dd0156223844b1e46111c02a8ed084930e8414382c7113908e631f82371a060a4c05082d8846f0cac32f405583b21124223805d00aa393c10a8041065e0cfc2f28ec11dde0fa40cb8e7b06922fbc112c3fd06be0d840ee8f6b0e9617fc34784f50b8a08362328f74832f010413680ca80ab111c6a08d3d08923c5c36c86d704d6076421c805d07fa173402a81971d82086c19683311dde142c6ff83e9055e089466b8a3d0f6a1eec3dc85ef0bd60b0c3e287eb0f9e39ec43c90ef061a046c03b831d01d603a4073837f005a36f40ad816d013a3c54752910f1f75065e2e68f1704d60c3c0cb8221046e1ed43dc87b71e3a1f543e78779197e167c2f78e7b02360c5c07f8dff09f235ec7d18b6c832f0ac4157829b056636f47778ea51e4a0d0431f846f0a1637fc1cb822519ae03fc3da859f1fb9015622384491e2e1b6436b84390daa139411c80551d82065c15782b31dde3c9439183410bba37fc35d84e90d263c720cbc5cd1a8234f436c86d704d6088411b87b50f721edc3ea87cf0ef232fc2cf85ef0bd639ec08d8315062e03fc6ff84f1068220ec3278eee82370d1c1b790ef05860c1a02ac5cd041a111c6a08d3d08923c5c135843900ba10641fe821b065a0cc4777850b1bfe0fa4157822519ae28f427481970f6a1eec3dc85a10bde17ac1618f1d0fd61fcc3e78e7b10f243bc08a83c9079a0c3403b8347005a1bcc073837f011a1ecc0ad811b00aa1dd211cc4e50b9a111c2248f1704d610e479082391e4a0acc11087b90f6e1dfc3bc8cbf0b3a2f9a11cc6d50c8508de08182210f6a1ee43ea87cf14c20d1c1b78349060e20ac73d4235928e34ec17a892e8467174c3ec421f84ca251a0ecc449088e112c21c823303b208dc1ef8439043e1b547a08f170c0e0d0c197833f1c1a3b1477e80ff046a372c0c982391e7e1c8401c8409101a1e74091823b89ca442211cc03909da1df420442378872112c22384490466087c0ec83df0daa1a0c2f082351baa03a4065807d10c6285c31f829f1d6d08d67db807d00ae0314697888a844f18f4431421f83c6089c10f89471e2d0766119803d007e0104113826503b108ce76d86831dc9089e72e86831ccd07661ef81d9043f1a0c4a38f2283b307642dc85ab0d4a19720f1c26b04ca399a0ecc6d51cba38346e58f170562236427284ed21f63cfa0e8c703140a02020d5c7710d8a1bba0ccc0d905b1058e041804104f1057623e86231dc902e631f846e80631bdc01840938946024c2e340b594b21aa47e0409390b2204404940958ee21762049c4a3213902460a59090811f27dc3dc87cf0f7a1e343da87c10ba200cc15c80e90d0238d405a8309061a08ec004808f01220b240f783ed0b3a18bc120834d069e227202cc1631fd501462f280ca809b11b487c8049947e33dc234404584860b62021c6c7146500c60f88543043e2134293400f854e174412c82c50d020162006c00f1a3600341988cc0801b003c68d912b001e346c8728d6f001a35dc27480311a66065c080844f03be078c0e881d9006e048c7c787bb065228e412d8043218500c6007832d1a3500360078d1b001a34fc1f183e50d2a0c9c00a8416801f01146708343001e34cc227820f0e920f8c3a081d103b20f941f38cc101fe01346bb81b7032e014468490fd21ba435c6ad8d810e5232bc1fb809505821c34018804915ba2b541fa878680a3113c1f183e700a101360068d3f21ce0132028c399058a2b3a026ccc1001e34cc657819303a207640d9800d1a7e0114670804d089e077c0f183e5067213ec51c9003069236041608abe809302540cc4045801e34cc0068d3f07c60f9c02180451a12437487e90d7052236046ad8caf002600cc67c84171aed01160078d330086113c1f183e707320b145ab4043857a0a8c0288d80801f0d040078caf067e) (ReplayFast.packedGroup 6 0x111c0038343038a045407d84390672000c30c886710da1f044058409000200e46f28def1bee17bc1a48240800f10e407d8005011e1854433886d0f8a1f044058409007200cc004800705860d0c21c84090072008c6f3833f052a0a441978647030a0eb2047c43901f616742f7821f0c3221b4435880b0efe102432a8039056e0d0c19f8de080670d0c6f1400f80062d4a002c129001e00cc2e580fb0892112c21c83df011e3d0c72e8005056600ec680408f889611241ef8129001e00cc2e580fb087203ac7348e8b007617bc30a808f10de375c3df80e91416088a075c5cb01f610e40ec80eb1c3a367483382c501d238b2094c00f0066172c07d843900ba0ff410a8041005a05b433f81e9044203ac094906717be43b46d2412980fa19fc0f940eb8cfe172c15c80eb025108860b6800f0cfe03ec59f421f8672000a0f4c4491d02003c0b6867f0066172c07d84390bde1854433886d0f8a1f04405800903d1087659f807f155107a622484391d6203a40948dca80130a84004416d88923d0c745800f0d060ff402e8215008200b401985cb01f610e42f7861510da202c0948dd7013a0f048334129806a1022047ccbf2096143a019c033088e3c92019c4470066023c15c82a1056e04a4714833f1d3104a62238dbd01d3086402e83fd007a29f2047c033001e19fc2e4844901f6111c21c808f0bde1854436886b10621dfc094821902da39340748bed1c9505b60948219001e03ec33f85c90872023c2f7861510d61dfc224844700ba0ff4020802d1e2e02a45f68f14825303ec007867f011e172421c85ef0c2a219c3e287c10012111c7524009858a18cc50f8009050d03a622384491c9a10e402e83fd02da365c89480e91c4e12b42388656811f111c73d40338566003c33f85c901f6111c21c82210f6e1de430a85ef1cf5003e07d8449088e112c21c841902520874455800f1f3e030478c8e7d1a8e352c7938dc101d21a04047803313ee38d43de87b921d620c43e7877f095a0c24186859908f61cc476f400f888e112c09480fb089210e402e83fd007a087c0168219001e08640f4421f813a07a4007cf191cfa3c9c0078ea683d322ac0ec8ebb053603020ecc2b3018104a6224844b03b207a409483df013a3a2475b82c517bd07a602e83fd03d20854422412987be1c2c0948a5483e72eb41708a5483b30ff40ec81e9042a010480341e98896399a0ecc44b05b2399c020801100ae2fdc06541cd889611241ef412985463d0207dc44b0dca112c07d41238d8e0d9a07dc0fb1d1209ac19c8e7281f7097c13083391dc901d625f856880ab262418088b080070154001812300ea01fc2258ee501f611f413082671ce6065c71d40fb88fa10e406580fa8247000c02a844b087204a4039807d08fa032c091415b97862d441788c348253000c02a81d9089610e402e812900822a3404082571dca39cc2e585ef0c2a21b440585cb081200e41a18df08253000c02a843901f6095c52641239dca38ec1338946823f1204739411b87fa10a40a8851709b21712083cd2f018903fe0738e1b04c238f207dc9471c75039e1338a1c8007015421c821f000500be349845e800b3d040e68e8080070764224828104d600bc05b83e901f6376c01f833101fe17bc70e8003000a21e408d82c300f6047a002c00301f60a0407f85ef1c3a085c2cf802f1bb60cc4719803f19be338c2248e5d016e0fa41d9826b03b2017420c83fd00fa047c16190ef068e3e8c6bd8e6302060c5c3eb87e906fe001401690b5020e04a43a183ad185e291460381f320fe039c1cd8849027e1eb2002c0fb050200bc6ed83311c6603fc2f78e1d0daa11240ec826b016e0fa403e8003023e0b0c87783470b3e3e8c6bd8e6302060c5c3ee880b1fd6015c10b80550b9610e402e83fd0046037c2048f75006a05b46ce400381f60a0407f85ef1c3a17ac2cf859d005e376c1988e33016e1b6436b80550b961f2c3e887d51016001418b834b068e000c8774005850201542e58439000a1022001c7cb10661f5410b8cdf19c6112472e84470872017420c83fd06320e741cd83990f661cdc7168843102a0b2c81780031cb602a42668e6307f2132c7f7852880071f4440587cb1ee2337c6728ce3001a1024001803508b6367423a8fa103d2072207fc28101f600bc6ed8331016e0fa413580550b96076422484390c2a219c43787d50f061f4c07f8123068e3d9c877807d0586047a091ce33007e0fa4224837f02b2046c03e811f058643bc7d18d7b0922398a08fce5d06160c1c07482b7053a36747348e2d0172027444d85dd0c7e08da08dc05d10f2020416180e5061503fe140826b03b201542e584390c2a21b440588670f8203ec0178ddb066238cc70e83490482000420440fb850200bc05b83e904d601542e581d9089210e436a805d042a01041a185e5065e065c1128ded1bc617bc1a4861516ce2c5c433807f00fa1fd43e082e1047903ae4028b5f100d02de05b8343067e37e205bce470682376a017c2810db21b5c13580550b96076421c8039005e02dc6718e47065a38cc07f80eb1cd23f144018805100e1f543bc877f0c2a16742cf85eb0ca20c5c18c86f321960dd444a8a6f09da1c4a075c0ff007209ac2e586d50e46102440188050faa1de430a859f062e0dd411d8a6e816f0cbc02a81d90072))) (q (ReplayFast.packedGroup 6 0x1f443c807300ba180c7df8217000211241fe802d0102002480680a9000a123a004c05700220714292400580fa3d9c7cb887907fa01740398217005a0d6c301835906d2036403d8fbf21e21124806827b051600241048201000a003c01882f105f2227c263876b14da2c7c55d87f7202205dc3f78b490746422437b8b4c80633e5c2608427183e0bd43b38b2515722c745359011093a05dc593908900622caa007c00f186a0bd4596400f85e20be45a840079c8e0ac46db40059f2e13042138369000a001c3b482ff14ce2c245808af9156e404424e83b716061a2c8448a92800f2b045c88b8916f229d43b39011093a05dc5c5908900622e3a002cb0b15022e045658b9317860edc0bb86fb1e9e2ee43fb90890fde40ac5e040018892112c1ef80011759000e83a8325012d0006000844900922d5444380e9224a0004224804916aa221c074800f000e0f9c00180d901e60014117860306b221dc0f3810f00650126007800707ce000c03a8001089201741fe804900e60364002860306b201dc33c90731eea33dc054802d030a2a0c7b14077800e012406c80050c06000c007835900e601d4000844b00ba0ff403b802d013e03a48628f9e813f403450480f3038d02061478673201901de007800700920364002805900ba180c7df83e70002043c0798f62800b001c03a805d000a41d416c874b09a219cc008811a8093212c007c00300fa09bc002912500023d8a003c44b08920f7c09d807d013d000e003800300fa02042258001000601dc13c4003800e0004224844b001e01240018114801f112422583df000e003a04bc65705a9020600187a280ef112422583df048601fc12b80070002112c22384390006126409440078102112c224800700ee01f41ef9165020e027a040c4390896111c000800704ae04a4225800704ae01f4224800107be087404b8081013f2894412408184863d8c5b9836d1725001e04f80068093397c1328edc800f028404b8f6710f2112c11780b322ca112402e808101b240340248201029e001a024c09710f2112c8b2805d0142020406c822f01663f5c7b38a570ee20122050c07b1499025e03a80010892112c02e83fd000a09e400a802303a2025c050814903fe04940b940a18872112c2238449000209e407d83fd00ea00140118015014d025e1fe8075000a008c00a80eb0896000413c80fb088e112421c8049039e07740518127000901260248075842e00a400240498092025c03a8603014101d62258fd722ca012403a84470002112421c83fd01f6001416c82e7002a01ec053c0eb01470f7c58c81288143112c8b283fd10f23de432481d8812f112c7eb9165009201d4224805d07fa3dd404b84370d8a11847b390b5013f01cc526409788923dd400084470872180c07d82d905ba24d439540758892112c1fe801300460094002822f0c0621e47b380b311223de41458a570152029414790730eda123c819809700b21a4c2704049889645947eb800108920ff403f807d227209e4105822f21e2180c0598049012e01d40f98feb013e02847bc864b21de029c85640a1a1e20294147819703cd027e05080a30c9501d6225800104f2180c89c83fd0092025c03f807d00ee095c224844700ba00b4355822f016643c410591651fae027c082814f021e43bc2808f790c9201d204fc1dd013e3fac362842e813f10e407184850f5205b41ef87e114a90126225800104f244e403e807700fe095c2238449087201741fe804903ba027c01680c30182038c87786c702a503060e68feb0d8a145c37784d702161db42b480c0813f09e40de80df1fd5012613c822f0166180c105913904ae45947eb843907fa083410f804903d2027c23181c50ac5012630190f107fa00b40a7810f21de3de40248649030e14dc0e2856c843f083413c822f0166082c89c916507fa3fac32b81bd1ef200b40a790ee841b09e411780b321e2082c89c825722ca073421c83fd1eea3fac36286ef0eda15b40de802d0186041406041bd841609e412b843903d206f204fc2f3013e02a45048cf71426283c3d887a90a9a2b2a0dec3fd227209e430181c50ada0bcc11780b304ae073421c8be9037907a6179822f0166082c0e681e90dde1cf43b6856d03e63fac0dec1bd018107ce06f820c83d3180c3a586c70d8a43bc7d8829283b31a8435885c4839b22ac40c8e530b9239420e2c69d0d5217120ded0f11a5e01b40cbc15721dd05b67bd8a250e5503060de8e5f032e05b406041bd98de2aa4642854d15dd065e0cb86831c21065e78c86811e4d05b615982b115d904a67688ee71c7620640ec4127824e05ca047c20901f100060e6808f00fa0ce4001800116a6045661b82f1178d00062258339011e073408a807d088e1acc2f2819701f62d247738ee50712000208ac07d00f6010410a844900ba17941978197044a03ec58c40eb8d8e40da047ca4d0672000c02082150892112c02e83fd00fe09b4115808f0d663f5c35086ad067e0cbc509822507be03ac54080e117262f245108b730ebe0bac09e836d16c641d416c8bb5039e28045e1849f207903ae5128fdb05b2075c0e783ad140203ac17b89ff14be28d40de8a6281d7301c54b8c35037a30e2047c939143228345114033830a41cc02c4009821e001e07480f88003111c0008f250f360cfc7774001800a) (q (ReplayFast.packedGroup 6 0xfc40ae825704e21ddc73987b50be20a6c1098e9282bb18142da815c843f1a147728267046500de02983fb007200dc727421d866e082e105820f80a6391c49e85ad0b760adc8838e68841724f40f9c2af127a16b42dd82b3220e3c2a0e3c3fb07fe10047688ee11dae3b8c7b081c6816b0fec1ff84011bfe14047048e131c2a147c27380b483973c1c0e3c8090509002e005818783e624f205bc5d30eed002e4bf80b7041624f417c82df0016071c0e58187041d072e10580b7127a0b7c00581c700a60ff42008e631caa12443eb877921aa399c0c3c2710f41002e02983fd0802002c73181871ca9002e2e9803b00161dda0e3c0530802387474385d309220a0c3bb40b7927a25fc17c89230692082c029893d08020db417c83e9016e09c470e8e871cee27ec1a08de2816f014c1fe8401041e398c73381c70396040c2e58a6f016d083e49e80270b7610042e9829b0eee1ed43db87d50ef208747a48eb702061a34107421d804e16ec1fe840121aa184c7988ead0b3e040c107c297072e0c62105c053127a009c1f883fb07fa10047888f1d1c9e040c346820b041e0d1c1a48e7b0b8609c44bf8f2305360be42f685cd1d4a184c1098866841f0fec10580531c9e100478e83fd1e2224f424887d71ede1de43f48153070239ec10682711e4617b42e682f90c2508363d0893c84170fec02982651c9d07ce178897e83d31b1c1b04187841a1242029c053127a401413682730bb6009c1f883fb07fa10041978343067e061c7728ee11daa3b2c23f8df11d7a39cc2e585ef053a09a4080868d1f9e3a4a0c3c33f200a095c2ed83fd03e6082c0c3834903d2124479b820d8fae3dbc0a94187a00a09b40c38e7683d3014c2e585ef03d1082e19f832f030e3afa0f4c34903d107ce20081871e0507a6107893d200a095c01385bb07e20ff434684910fae1f6c7b785a502a608f413f82c3052a3ab2029d00504da09cc12b85db07f60ff42008f111e3a3c8c7688e7b0bda014c1978ec1069212443e1824083b306041d441d196c210ec2208f368397395421e8e66838f100473184eb016d07163908a42816b0ffc20089c701be41dc042853313a2072c39c8591016906f62d685bb0e4e3d8a0cbc91b0836245a0c3c3e912fd05b6336866b02b7256405189a282af1af435f8cd11355054e2f88826829f0ff41ff84b1099d04ce09681b2825312cc26740e78182039c47f411b8aaa037a08bc3ff080225c40c68996822b063c2b441138cc22822085c7c712cd03fe49e82fb136d03ee3b1858281d703ac4f5876713e103ae3b0876313d103a61fd8401026a1402073c9ed0a86279206fc3ff080244b2060c0c10a92153c4ee40c191f6150447c40b5816a15442a789ca816b23dc2a588fa814719e405140a788361cb481840a387fa0ffc071849281431b14668409f87fa10040a68514812f0fec2008f471e4213ac70a409387f60ff420089af134626ac261841b142902160c1907680eb038c7bb4073863610b202ec38d1ff901360ff90948027407483a84308003000402686290bee10d409d8e4120ea228c0718cf70cf227e400985a9052e0e1c56d40139a220ff4009916300e60212026c001027601740268d4480e7055c04f8f9680bb344402e83fd0082021404380d9072a053403a807300cd01d683a8cdd05b101ce67b86791ece027c03a8516809b1b9404b80a3009a024c1fe80011a2204ec1f3821700ce180c7b38075016a022402e8bb30be617f420c86b7045a1d543ab815b01423d8c5ce8bc700e612546b387cd20e5024e0008067011201745d98092809b00043728097011201745d9804d00ce024e2f982ff05ea106453a8b8501262e42026c0010dca019c04b808900ba2ecc2f98c8500021b9404b808900ba2ecc043803f139a458c09d8a8f203a3d9c0ab80750a2e019c2f985fd0c0604cc1f38d1100ba0ff402681e701f212540538183018213cc66640c18376307c7ea83b306ee1a2a053c1f71916307c57783770fcd013628b85f3042e0f9c0e580f704023dd402680a72112135441780c10d621dca060c7550a6201da053c85b0ad9028e1fe813b0dca085c00081330c0640747b3815700ea145c34985dd001d024e0fb8092814307dc0fe8a96813f0f9c102806f03ce043c0528a26812f0004372901d1ece055c03a85170276019c67b8133042e0f9c688805d07fa025c1028a4c812f079c05284cd070a05ca03bc69709c101d62ff86d1086901ce307844280b30534868400581ce387c07f40018276000402c8005149a224c06c82d90c72177435085fa80b30014024c13b149a015c0cc40338596415c6814005800a2932007cfdb0b8a18fc7bc400986ba0e9a002c00100fa21e47b3805d0c063efc8788217000a198c01883fd0d56015c38d87170eaa1b2c2ee85c4800b0014000807d1ece112c004800f0d8e00be3b686ee801f0174224800100e601f4002800910f23d9c3018fbf042e0ff402b900d001e00b468181850f99003e7b388790c060a2c05480a520e6123c02c8fa30d361bf43908538801321e40188640800b000403e8879006201743018fbf042e11241fe8fb906b200140118009201a340c0c2800f091e0cec0178116801f01f443c80050002003c018c6390c7e4032007c0231ece3e5c08988790c06085c1fe8009201a340c3e68662800b) (ReplayFast.packedGroup 6 0x106c7878f290936110445c80df1e6902d64798037134e00ac0108027003212ac09b811d0169028e085817b02da4084479817902c226ac08d81f301d200ac010802700320ff41ff80a3099e12344ac89b7117203341f081ed033e265409084ab027e42da0cfc0e9080210e430484a71a323cf20bdc0e9080205ec0b089a3095e26dc68c89950c123d220bdc17b02c300dc0b089a682f7042c0678027003205ec4ba8995096a067c47980c50c55067e25a88b9004e0064200818f018624f40578dd082f705ec20d89aa82f70ff42008f3082070ffc200810282db033c1ff840112ea06344d741619eba033c1ff8401031a25d2085c0370b7e16b435d40eb819e0f4449640cf8b7e16b401b80cf0d75037e03c8626819f033c200855b004e006406480eb019e1bf406f839700420064200893d00a606f41dd90ab121d03ae06784010ab623ca067c3dd01d203ac4d785730dee05840cf816d03de05ec37b857307ba03a401b83fd0802269c45c854703da033c4db810b102a072443e81390a2a26aa0b6c49500560084013801907fa100425a89b7132a1d840b6810b0c12211c41481bf13561f1c04f896709561b048a8835683df03ac80588f2833f0584075819f1346028c7ac419f8966268a0b0c9af01d61dbc810819f0b2625fc10380e90eca00dc0158021004e00644d388f30956151c1db837b02c1067e4db80eb204223cc0cf897e82171d841fe840102da1cdc35f86c1021626aa0cfc19f060622e20cfc53d01d603a4104819f01563f2c7aa419f876e07bc0158021004e00640cf86f905fe1fe448a84db00f20dec255415f8a7e269a089c4c3156103ae07583dd01d200dc1fe84010226269c4d989b702da26bc45c88410ae214fc37b8fc702be26aa089c3970226268c2bb80eb07ba03a401b83fd0802269c4d989b702da26bc420853f093a1bdc4d5833502bf1f1c42a8d0512cd044e2d680270b760ff41ff80a3099e0a6449e805301ea044a0aec905010903a62df85ad0b7616d44f8897f05f2252205ac3fd07fe10047038e0b08e6380a04bc76f110102161fe83ff02b900de35c8036808b036402240378b5a009c2dd83fb0032100401b8131010a24f402985010abe025a042c0371366021403f80b512fe3d4c074815f05ee0be403c88c082bf028c1c785bf005600842d680270b7616d400c8937129225041a8836f1256090c7fb831b052e41a2076c2df05f2258205ac97f13e60be44a84085810a061c49240859366021448a80b512fe0bfc4f840e9878624f205ac0e9016a07f44bf40e986f225fa05ac75d02ae03a429e9008810b0214472897f05fe23f2042c085016a26ca060c0a3112d02d62a781f1004e16ec1ff84011142057c378864d01820a5c0c6897f13c624741bc84bc806f00dc4d980ed016907ce2ba857313a5072e0108019010503b62af80e8816b24f402985ad004e16ec00c80978cbe03b2042c3c7127900de4dc8085012e14f449e8053006e25fc0fe83c3016a057c19682b31c65030649e8053141502d60fe83c31c8e0acc0af4097880204641fd8500810b13940608097010a04d405a81f703e637ec19f81ca83e702140f941f7810a1d74107854113c623740fb820b07fa1004881867b13a61f1c4b4420f804e16ec6fd83cf067e0a5c6ee829b1bd102d605a80850b7e16b42dd85b5118e253c4a281cb0a820ce46f9820b86f625fa0f9c541135d072e1fd89450a8238042c28ddc818313f449e80371bda0cb46fc80b5878625fa04bc58107fe100449e8097016a0cc41a08ec71d7e153c06083bd031a23aa090c3fb07fa04820e3c76b0ebe27b20e2c1d502e5057606d849282b708147e540cf81a2033c0ad412188a601fc235411f8056008401380190955040e4bb818d13a503b60648f62806f0c3c029893d0b5a009c2dd8097006e03b4332811f03620f3c14b8a0881db014c49e80270b761c841958297141500de04b800b0daa16fc2d680ed006e1aec392820e806f0fec02980ed1c9e071473485cf0802398c081815d1c76025c00584e509fa376c01b840d100620343ea879d024212420e2c1c5012d03b62d685bb038e1994029893d01da3d8a0e3c097127a1c940f9415d866e047e1058097812e08741fd84010676071a04bc11f00a624f41fd815d1c9e072c04b8341055e3bba0e5c3fb07fe3c5479084011e3a002c14288390fbe12441b7897e82bb014c01385bb07f60ffc200815d1cb6398c73281030d1a147c7f784c9107220d43ef881d063243a41cb82971c5905760e58097068205741098f06839724f410f8341055e00ec2e983ff08023c0c0e58efa843f0fec20081c78a02269a08fc05307f6071a005c05307f6002c08f821f038f38ec76885d30076071a10fc053127a0fec2da8401043a0cec19b8501139e0e441c386ed0d5a25fc48c8ccb13a20f0c174421d8676025e1fd8401016a025c27484ed1e39084e1fd84011e06139c777411f8016087408f821306823b2a109c0531c760576157893c823f002c200821d1dc21a3408180531c760fec76885d307fa3b5401383f108fe057405086b3138a087c0c38777046624643da842104e21f041098e73023e430210fc0531c760fec76883fd043d057620083fb001611fc0298e3b1da20ff410f800b08023b84346810300a638ec1fd8ed10ba60ff476a893d004e)))) (q (q (ReplayFast.packedGroup 6 0x41d410c82d3019a073c3a5879100a6075c3a281dd0e7a14f410d8219076216544d088f112e622dc4b284bb0aee05dc0f680291352112428c4029843608641d8897307ba26942e080290a06051426f87ad0a76214443e89ac80a71cf42c88753042a157422c8482806f255449382f912bd009e10c8027006e0a6c05d4037842a08642268e488057085410c890e804f16bc2de8660804311645044019813603e2005c5f904e23fb2004c93d00120be44bf4009841a006400480370b7e00ac1ff84010142002c193818d07223b84359898e801700dc36a800b0042083400483fb07fa3af47608ec304ee3b2421e899c8043083401b861f00a6095c00480370daa0fec1fe83911c763b4476a8ced1dc9006601b838712fe006447183fd08021f1c4eb813f001200dc49e81f502ca1e7c01087fb12f60ed4356887b13e5008600480370daa002c18d8ebc803300644ce807f0419006601b8043071a0ff400485ad07f616d421c868504e21892004c97f001224f417b88b88013021444b80850182008421c80370b5a16d400c80a1041218940044019810a03041f683eb004200642df85ad0b7616d41fe8401004e231446b88df04d60dac24b8443119a106c0394027810a027c0608037080229c4102800981b20f9c0108369006e1b5401385bb07fa014c00581e322ca065c80682d9052e355c76180090b85027e01b840114e2021406083ed07d60084302893d05e2245c48f8197092e110a042c0790032232c17c88e280e71f1c41b402180e6021403e8020810b0084039801900f22342039c02100e603fc45a407380fe006408f4021804224f40c38792804325fc010891305fe2672010c07b0032231417f88e280330214039815906d200dc4bf837700321c0c0a7807d1306027c485891f0d8e248c335849d00421814228823f127a014c5ac402183ea00dc359802f123224941dc854b0de6228200cc15900320084043808506d225fc03980270b760a5c051827107563d4a051c0270b760a5c01b897f127a459480680ec813f0db41bb8908810b01cc0ac8369004e16ec14b8ff11eb225fc834836d0109024e0a98597016d02164b68303115d01ce4bf836d12ce02d401b86c7010a25fc1bb81f507b610041ff818d02b20da41fe807306360c7c09c81d503ba07a406182430126027c0e380a30926033c05640a3806e01cc0ea831b004e16ec05140ad937626fc07e88f4813f00dc1b4831b03d2090c456803706d20c6c0f48243015a256c04f80ad87fa0ffc0944093816a0c6c1b480370d8e0c7c03981d502b225fc0fa8377010a030c0f48243018a1acc1fe84010f8e02bc06980ad08e2075420083ff031a05640158019019e04dc477856b012502b601385bb015a23da069c13908020ffc0c681f303ea0f6c06981790f0a210c06f89d913a2267c261841b0a0d037e0fa83db027205e43c087a5078a208c4d340d38056056400c818f026e10041ff818d072e0ff408189c7022e047420d8e04818b00dc18d81e9048610041ff818d018a257417689e0818b00dc363831f038e0c6c0f4824300e6075409c840107fe06341fe87c703e607d41ed80c513da1bc406788fb01ce05e41e28781112a1c4a067c0270b7602b2062c0370d8e0c7c0e3807302720f6c07e8037063607a4121807303aa009c2dd829507520f3c47482df11cd030e01b8369063607a4363831f08020ffc0c6891d114e249437880c3123e150448183c31141030e01b80190e06207a05ac03702b20da407280b5063607a41218ff0816b25fc17582f7125102be3b8894c815b0f3c14a83a8810b25fc1b6808512da0be4495408592fe0db41bb808506d200dc18d81e904862452051c7452049027e17689c2810b027c1b48037004e22b4051896100e60c6c06981d503d2270c0428745059a0ec2051c2ed12b1027e4a982ed12d900de074809f041600dc47980a302160cac187809f015a03a405780a302161bfc0ce8966815f1d8c360813d06a5028e0678974806f033c4ba802b006e027c0ac8019031e04dc05680a307fe10040c689a70aca1532056c0a31365027e051810b019e03a401b802b0042009c1f883fb00320ffc2008975134e22944d9816d095606340af809f1356058435f80b5117207ec2c38859108620f4062850911e61594061814102863c7c6e98035015e02b43bd80eb0f123c141b284ee818b033c4ba8181021603a435f803702da269c42181130f9a259a05ac0b500420064015802700f612aa05ac0a3019e00dc01580210b5a009c2dd801907fa0ffc20080c512ea26cc0b684ab031a057c2b280b5029a146c39d866102161bfc1e88728818b031410080a30216033c07480370056008401385bb003225d44d9816d095626541f19051030205740af89a306fa03ec42c8843052a03643f689ab02c2055c20d8504818b037c0e581ff0216033c013801912ea03141e981810265037e47980a3019e03a401b802707f600641ff840112ea269c4d9816d132a22e4061818d0a8e1d8c0bc84a50aca24f40578dbf1166066a05ac40102c23d1a051c02b0042009c00c80a3013e12ac1fe840101461f1c08580cf01d200dc4ba89a702da259c05a837511e625fc3b28175127902d61e985610656080c0c08331036d028e08585ad07f616d41fe840102f640844d581610146268c05a8121132a) (q (ReplayFast.packedGroup 6 0xe602780d30afe390401c843b1aad00e62bf8e41009635e401b8039196e034c01d803d0ea208cc43088030faa021c6a8825919ea085c02d800b01be0d1c248808b1a2d021e8a980871abd022e08480d0810f00dc069803b10c2200c7b8880f009635e401c81ad007a013c23984251266021c8598cf2810f013c0698037007621842398805105a00e43a881e501be3de40258d79035a00f402780d30116039411a84ac8073002466240378012194c672400981a6031c2758009228a44f48a980370b0a13146568cb4806f339406980c709d6024c0048101019e454c01b8193196500de19f8d348013357c06980c709d600e4049840710061f5440780870bae15fc720804f092a100c0f28d57084a33ec10b800b0bf2037c1a384911a3e1a541978009006e3392043cd7f010e09840594087810e024c0698039080e13ac063c04b1af2159c6b94087823207940f081d303b61d3406386d501ae021c13a8339065e05cc1b88a3881af20143bc8093009e034c6bf84ff0b964442063c8050ef2024c06980c71afe13fc30b40c78bb6021e0438ce48127034c027857d0afe024a043c04f01a615f42bf8087012710e421d84311aad021e4a380d2809f031c06984030afe15f421c84311aae32ec6bf81e503c2074c0ed804f198a0cec51c808704ea09c46728cfb0662035c049408783b607940f081d3009e331419d8a390686339413281d3009635e40278cc51a0e031c21c857f0afa10c46ab833b03b607940f08a391a6a13f42b38d7301b6106c1f48b28809f012c6bc85671ae6031c06984391ad605c465981e503c2074c0ed84eb0202021c67285d31f6634d402780d3009635e42b38d7309d604040438ce50ba6031c21c8d6b02e232cc7d98d350e4a03ac201857f0afa10c46ab8cbb1afe0da412d80e919f503ae06985d3009635e42bc857b022a3482074c1e10e9a449c005409381a6096c04940878232031c06984030afe15f421c84311aae32ec6bf8d6b02e232cc0f281e103a6076c3a68041067209d451c8173010e207c197833f22be33ec68f8d3503660d241f4819315ad031e06981e503c2074c0ed80e91ad611242288d571afe13fc2e580eb1ae6031c46484eb04d2200c40287c10ef202cc0738ce5067228e4131861706ea054a063c04b1af233142338cb301ea06b406340eb8096159c6bc40e98af215fc69840e781a6097411940df80b609c481140b183260aec05840db8afa15ec2bf8b451682130c5a140d381a6350a06bc3491a3d034e02585231af10346697802c819f00e48aa404b8af2012c5d580d11909012e025857b0a86034a025c0cf01b6012c09a85790af6035c63e8c870a8a31b2025c0db019e14f43a3873f0af615fc1ea81350e52137489d804b1a8635cc6878d5e81af035c2a5853f1905035e638854118d5033e29e81d303b6033c0da80d701b72b1457782f915bd035e0678cc5032a32ca067c57b0af2035c06d8fd5019e2eac068c2f91839033e2bc857b01ae036c7ea857b019e15ec06f854101a1037e17c8c2281b715f42bd84d281af035c2bd857f09c5035e6b9857b0a3e034e63f8ba901a30be460d40cf975215045d840898d621a8402a406582c6022200fc003003e0bbc03240178436085c00b40cd83fe406409781c480cb0b844a5406180ca0182062c3851ff9003e2fc82170bae1ba43738a3b0c8e0152004c009001d030e00490788183002421540bb8012289a05bc00920b502d60049058815f002444140ad80121842053c0090315028e00490bc814300240be409f8012035a042c0090255020e0048fda80ff00247b5407380120522016c0090059015600485c4806f36146b58d431abe0acc340838a8057086c10b812280531dac2c540279ab2000a012c037004e0094014800305da24c2012c0250053086c10c802b1fe600a2029c0db1ee900ae0018037005609f4029821908b20154750402b805600dc00182df12dd015610c8215006e014c001827d05663892015c02b043608641d4818110e100ae029802b006d014e02a8037043608641e183c700a607644764055806e000c16f8990806f24c400182ed129500961718002802f230c7fb8906800700dc0018017112601cc042849f117d005e01b80171126007e45f88b105f222a200bc09f00aa243401b809f218e1d2c3c88963006e000c04f80a10146086410b82d303ba431c3a287510e7a039401283e70b5e44e4720801700fe25f42fa80a7145a261200bc01f002e233c041909f0c3e2632051c38f0722233c84f898c814300944c0409f8006015401b809f06060e5c0428921005203440fd8025042e086486382d30e9619a43a281d703ba1e444b580a106d20db41b7913911c227bc03f8e41145a266c05389d481431dac1ed84c70d161ff429e882908f211dc20c84550a3214e44ea89df0d860514290409f806e0c0c10d82170432431c1698745059e25e2042c0251381000e001803713ce224c45e8303130d015601b889300aa22fc17e898880ab00dc44982ff00a901ce0018037004a021403988bc810b000c01b8025095212844de4073893a22ea029c93113220ef44b74029929626241da8978804b038c33c8456800700dc44990c70e7a000c7c182150ac211645238482800700dc10b8025000600dc863821704320b4c0e7873d0b2200dc44990c7042e) (ReplayFast.packedGroup 6 0xf8c01d40479956281c3b9804681ef2e1c12a8bac80eb2b0456583031405017e7b3807500bd03ce1c88e2281db01f4711400f845e003a071ccf7147e01d202fc879049a093c02f8492806f069c0d1803680ab053428b873b0e861d2c02a4023a11e3d9c0714015802a008c8a680ca81d729941b68abe807b00f449f40e98c1a2f1a071c67901c60b6a073cb1b1ef5002e00580e1827603760488198819308c4063c1a9034a00da061c3e5210a023e086808e80d7060c2ac806a81832bf45cf860b173902ee02d83aa81730244806813a816f2e7417f8b84813316c42d4862480b7433c02d90cd01b20b5a00dc099003502d601280c081670374059408b87ce031a00fc893003d021e1f3808a8037006c0434091800e0382047c111006d0226012809e80ef00c4488404b809601da041c0f701e200da02ac0550071018e048820500c6031c128405797620f1484940418096138201fc185014500f61b98b9506d62dd201dc03d176602240164033804a06e40dd803f016900c65b081d11e2210fc791401d8b4e16cc35d401180e600b401d8172800f041400e8041000e004416e4007803a001c041402f814a0a5a008c0310bd1001e02b80d907ce0104013801d000e023c10080bd034a02fc01982d907560044017408f80ae0104013803d2166023a019c5f900c600ca02bc2dd0083010402b40838bb63d8a02bc0571ec6176c00e4057803a09c407780ed0756066454a80570cee020a044c07301d501c607780f3007a028405e8088803b001c19f80710082007407a83df016d007600e81c2816f007484040af80da0322035c2010369007600e8d9880cb0b0c00183e700720b64057860104a5015627b86cd00a90076003806b06660b0c001822b01ce08a419e810f04da030c16c8199003a073c0ee817300c902be36786cb00a902b6161800307ce0a2c1d2808980e600da035c07100d60224056803d22ca041a056c06b007a09bc88a408980823d8c02b810300d701c4035807d0d6901c60208f6280d701047b1809b00d601f406c82c300060f9c00380f501e602740388089036202dc009908f02ce223204dc2c30006023e07f900c811301f40804071813a01c406440838586000c146808880ff399c727843d1ca9011e369803880833df4003400f8db6186a003c07f004a001c023800f0106001c007804707ce010452e8ffb103e032c06c824b0122031c2d480111ef2029414b81850175020e02080cb0022030c16c801d14d101fe00782dc80a70f9c03980c6805f19cc0418323052d003e00385db005e003c03f802f056e003c084402f801e03a4047800f053a03a4085400f801e03ec512400f801e00bc07d8047000e03d404d8e2f1d36045422081c10225003e07d8a2501ea00bc02385df022e02b4035800704e608ac113800f00ae011c2ef80ad00a6441483840ad8916262c77f843d1de900be07d8a2501ea00bc08b82b7053a03ec023800701363aec74d844103823aa204dc06b004a027468a82910c8e02b4057402f81ea03ec84680470bbe045c14e8007045208ac139811907d2101443186630b6218f431d8053075e41c404d902105a200ba04dc0c9013602e2017c8651d65003e007802f22161494029907082333a3c74a84411d21045e07d80471c5d03ee00380fb004a08ac0738199020903a6003822b223d011e0748007008e043c42580d905b200445e540af815e0c8414841159d3e0a8478641139d320a84779410f80fa041608282f705f6307a085c2b51b55011e07d80471095042615a8dd681f709b4003408f9d3a0a7c6db4047808e001c03e8bcb0b4e409a023c08f000e011c07d807f9b6e0ae4785404780fa011c06c822f089e009403f408f811e03a205cc0b905c6042205cc0b915c104265e883bb15a1023e04782b5056e001c07d841c81ff004407340fb8bc203ea047c08f01d102e61e383bb18723f84603408f81720ad415b800701b203fc6e7808f04da0004847838281ff0364117844f000e0094023826d00ff3fec0798bcb0b52004469780bb201a01fc23780eb830a00da073c0570d42020a05cc0070bc201f45e5403384a602d403f8036800f039c00380ed006603ac4274033800e03b40fc8d2f20a634bc01e80bb07ce03cc80680b9006606140868fe50cc503ae06c803101fd039e07580e71c8d04160c88a54820734bc8294101988a0be460540eb85660abc0758f0a81ff2ddc16c40eb81d603f631f85dd0cc103ee018866081db2f5484040eb85360abc74e40e9944a01f416e40e7856e39a2003c635000d036e0398db081af1b140aa40d3920a0f5a068c1ff00d2028401b80d501de02140da4029894600a2067c3e5029600da063c20501b200da059c28b031241147bc4093829a05ca031c06300be00da028c04100a1003e3a585ff00a610ca004c009001d00ce004803280ef002403b404d80120132045c0090971021e004881280db0024036406180121a5a027c0091f31012e004810e80770024082403980121d5201bc00903cd00d600480610865002601b857f001200e42338e4101a6013c01a85d3007632f421d8409101a1efc1588cc68077012c6bc80d30ba600e401a8093081220343df8cc70576341c69a4039807232cc2728009009635e42bc857b199e331201cc04f092a034c6598037007235fc67f80e70165))) (q (ReplayFast.packedGroup 6 0x1c0488bad14f22dac5d58baf001e0662000c0010035005e0038a1701fa005a00dc00701ed006600c87690ebe322a00ccc1f0eb6308a00bc09b0005002e0058a65000201d2009c6c720d5002e03a8017159200640098acb15820bfc55b801715922b2c3b38091001606641218abf0036332200ccacb15820bfc00c4017802e002a00dc15901d62b0200bc07515822b2c00b82ff156d005e56081f5002e2b1c09f815901220664121822f157e03ac3f28354802f006c00b8acd003a280c00580950ee23f0c21c86c501220f9c01c80dd00ce28b4289815100c214b427984e0803b2b2c1818ac0802f005c00dcac315962b0418182ff1406006603e8ab6802f2b2c3048acb0ec20244560800b06060bfc5018ab7033208bc1218889157d005671182710009004e56184a31595004625a8b7e8017001c0098ac0800b02440cc8003800e121a000c00100f2113c11780e08003000c096801700f6000c00280bd017e000406d807900590016000820500f2001403d802d00d2005c07c8003040a077406a808502e5001603c8001000601ec01680f10142020c0b580268003000c005807900f6005c00080f500e2104410b82150119000600b807b00f201bc034800300160814000800502d20494008803301a206842db82170b5e085446d8035081e01da002c2050002005c0854001800604b4078801700f201bc03480030016081405a8019212e0f5400280a10fda00ac6a4807900a203c410287ed092a005c03d806f00d2002c003800101c202e40318601003a1bbc7eb87712156005400d868504ca01fa00dc007016d001610c82150042001200cc00b2135005e001816b002e03bc03880c70049005e0b5816f000608141c28393212e01e402d8048802306bc04480368007003400d80d9002e081403780690586000c00f816f0032004200fc0170036008c06c82c3000601e403d8629040a01bc034805d003e00c4008401f804601e403d8629040a017400d82c3000602640b5808b007e00bc05d401b807605a400f807b004601e4016806f002e081401580a3013e006a01dc01f0046037c03d80790c52010c016820502e6051c02f801f040a05cc0ee801701f1007e00f80228057051c0934023840a005c034802b01b201bc01182c30006004403d803b02d2006e00d80f8807700ac102801700d2036403780230586000c0088079018a00c606c80bb01f20204145846e80330064027402b80f6002c2088079002e016401e402380f601e400b800b02d600ec1c28105058603640458003007e008c0158411006100ee0b58385007a0b0c06c808b000600fc01d801702b600f603c807b05c900ee02d8a94805701ec83885a700f610c483886e30b6216cc0158054803f01ec51b4017801a081401d806900de01e403d80f1003e005a013c07900f60814034806f003f00b400880e1017217e40528062802f03c403c803b040a010400f8017007a033a00fc0f1003e013c01d807900de01a4102802700220294084401f807601e40788041040a05cc0a381d500de04ec023801f00a602cc5084047807601e4078820502e6075403780690276021c00f805301020f5c06986b70e3e1c64032404180f201bc10280cb0b4e01040b980c521220382020c20500f201bc03482150022013c01ec0a5017100ee1c7816b010605ac1c28027021900b62db85af0c49001610b8215000a2402011c0e7004500ae0058205014e010200acafb16062c245828af9160e07f42114013883e2b2a005c00b025e005403c806f002602f401380da80270054005812f040a042c03d8205001604bc00a809300d603342af84b7020a004c071401582d6002c09780ff002a03bc0158025020d00ae055833f019100560b58079002a359c0814015801605ac078804d00f20e14080400b840a00f400583e5029601b4034806f00f201ec077802b0c52011c10a802d0076023c00a833906c603ec088402b82960f941c6802b0021011e01e80ef0016052c10283e500da0e1400bc06f00d20f941028011042e01e41a3820502b2030c00280170145002e03c800b026201cc01e80ef00f601e40348047004a08140b58097013a00ec02d8d38812f00f403c80ff01ea016403d807901760b92023c131008d023602c80051221011e0238073807a01e41028173028e009c02fc079014602740844059800200c2023c03d015603fc102816f02d601bc1998231015d00f6087820500b2043c102805f007a025c087820502621acc0b981df008d00f60878205007a017e0a590d0807b01e4028807b00f201bc02f8025021e03fc10280e5000e04c435981730c52030401e8073039a38f46d98df51d9a02340584097812e198a023c5dd0d72011a02fc05f01e202a202fc0e900be025c03c806f07ae04ec043c205019e02b40434077800a01da088c35f06c61804813405f81d2017c1f2814b010602a202fc05f0153043c10289f480bf01ec03c806f01d2081425b8105003e022c043907500e602a402f410580f204ea074c1d5021e081486840c1820a03045c180e8821f0e1403c816b02060cdc012807902d6043601f8100821708440b94109817604ea083c00d00e104165868b8315f9040e045813a8203038402dc079219a3fb402d808b0b6200ba01fc189007d011e292910b008d03fe03d85e321c503ee3a58f788077) (q (ReplayFast.packedGroup 3 0x560038001002329e40488e2300062ebc00d8bad033208bc1218b6b060a21fa002c01100361e9c00240119c46001c00d800f175a002c5c38769078a2ec4356807d0039003e00d80010032003c0038bad14f22eac5c38b6b002203b45cb4011827a0db4222400f8036003c00c8e23000603640728001000e01f40488bad14f200145c3801716d60914123836d0022005476e4011840212cc008800d17462e5c3b8817f107e3b54025841b01ae2e9a00cce230006090c002400f80360004711800f00fa402c00c801d9c46000c0038bad14f22ebc5cb80050c1208bc121888916d5003e00d80011c46000c04880450006) (ReplayFast.packedGroup 2 0x2001c00880f30122388c00180150026001c0008a7916d604f400a80911c46000c007801b175a001400580e5033240340f58b87002e08bc3b4836d07de1fec3fe87e310ba0d545d38009175600a44a18b97174a187c3558f5f00ad002600680090355))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23332 : (runProg 6 (evenMask 217) (s23332,get4 s23332 0) p23332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h38 h44 h68 h86 h88 h90 h96 h102 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4749,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5645,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z7133,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u68 Z188 68),Z3854,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1037,(R (R Z4949 u86 86) u120 120),Z1037,Z1037⟩,⟨Z2010,(R (R Z5809 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u24 Z2875 24),(R (R Z7378 u44 44) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4190 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1201 24),(R Z5200 u86 86),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2184 u108 108),Z6302,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3162 127),Z7716,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4522 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1416 u26 26),(R (R Z5360 u86 86) u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2454,(R (R Z6682 u44 44) u108 108),Z2454,Z2454⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z886 u26 26),(R (R Z4796 u86 86) u120 120),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1773,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1773,Z1773⟩,⟨(R Z2694 u120 120),Z7186,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1080 24),(R Z5018 u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2040,Z5856,Z2040,Z2040⟩,⟨(R u122 (R u90 Z2995 90) 122),Z7442,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4242 u120 120),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1267 90),(R Z5258 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2303,Z6444,Z2303,Z2303⟩,⟨(R u122 Z3220 122),(R (R Z7759 u44 44) u108 108),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z703,(R (R Z4590 u38 38) u102 102),Z703,Z703⟩,⟨Z1456,(R Z5381 u86 86),Z1456,Z1456⟩,⟨(R u49 Z2516 49),Z6915,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3718,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z941,(R Z4854 u96 96),Z941,Z941⟩,⟨Z1830,(R (R Z5756 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u113 Z2738 113),Z7239,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4040 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1096,(R (R Z5077 u86 86) u96 96),Z1096,Z1096⟩,⟨Z2083,(R (R Z6150 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u63 Z3025 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4284 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5285,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2351,(R (R Z6551 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u127 Z3252 127),(R (R Z7824 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4638 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1514,(R (R Z5409 u86 86) u120 120),Z1514,Z1514⟩,⟨(R u113 Z2538 113),Z6998,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z977 24),(R Z4901 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1911,(R (R Z5792 u38 38) u102 102),Z1911,Z1911⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7276,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4110 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1185 24),(R (R Z5145 u96 96) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2134,(R (R Z6214 u44 44) u108 108),Z2134,Z2134⟩,⟨(R (R Z3095 u44 44) u58 58),(R (R Z7673 u44 44) u108 108),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4360 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1389,(R Z5323 u86 86),Z1389,Z1389⟩,⟨Z2390,Z6616,Z2390,Z2390⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z753 79),(R Z4700 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5501,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2574 113),Z7057,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z793 79),Z4769,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1735 u38 38),Z5693,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,(R (R Z7147 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u68 Z192 68),Z3861,(R u68 Z192 68),(R u68 Z192 68)⟩,⟨Z1048,(R Z4980 u96 96),Z1048,Z1048⟩,⟨Z2022,(R (R (R Z5814 u38 38) u102 102) u120 120),Z2022,Z2022⟩,⟨(R u49 Z2927 49),(R (R Z7389 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4204,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1205 24),(R Z5204 u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2212 u44 44),(R (R Z6330 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,(R (R Z7724 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4542 u96 96) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1428,(R (R Z5365 u86 86) u96 96),Z1428,Z1428⟩,⟨Z2478,Z6703,Z2478,Z2478⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z904 90),(R Z4810 u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1799,(R Z5730 u96 96),Z1799,Z1799⟩,⟨(R Z2698 u120 120),Z7193,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3986 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1084,(R (R (R Z5026 u38 38) u102 102) u120 120),Z1084,Z1084⟩,⟨Z2050,(R (R Z5935 u44 44) u108 108),Z2050,Z2050⟩,⟨(R u122 Z3002 122),Z7451,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4256 u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R Z5262 u96 96),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2319,(R (R Z6476 u44 44) u108 108),Z2319,Z2319⟩,⟨Z3227,Z7776,Z3227,Z3227⟩⟩,⟨⟨Z711,(R (R Z4598 u38 38) u102 102),Z711,Z711⟩,⟨Z1494,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6930,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z951,(R (R Z4859 u38 38) u102 102),Z951,Z951⟩,⟨(R u68 Z1851 68),(R (R Z5760 u38 38) u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2745 113),Z7246,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4059 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1136 24),(R Z5084 u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2108,Z6162,Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R (R Z7624 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4300 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1343,(R Z5295 u120 120),Z1343,Z1343⟩,⟨Z2358,Z6558,Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R (R Z7834 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4658,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1521 u26 26),(R (R Z5416 u86 86) u120 120),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2542 49),Z7007,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3794,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z985,Z4924,Z985,Z985⟩,⟨(R Z1919 u102 102),(R (R Z5796 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,(R (R Z7285 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z369 24),Z4132,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1189 24),(R (R Z5158 u38 38) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2143,Z6222,Z2143,Z2143⟩,⟨(R u122 Z3108 122),Z7685,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u68 Z593 68),Z4452,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1394,(R Z5342 u86 86),Z1394,Z1394⟩,⟨(R Z2398 u102 102),(R (R Z6634 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3273 63)⟩,⟨⟨Z758,(R Z4712 u120 120),Z758,Z758⟩,⟨(R u24 Z1617 24),(R Z5595 u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2594,Z7078,Z2594,Z2594⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4786 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1760 u102 102),(R (R Z5714 u96 96) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2668,Z7156,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z199 1),Z3866,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z5003 u38 38) u96 96) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2028,(R Z5825 u120 120),Z2028,Z2028⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7427,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4214,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1247,(R Z5211 u96 96),Z1247,Z1247⟩,⟨Z2235,Z6344,Z2235,Z2235⟩,⟨(R Z3199 u58 58),(R (R Z7736 u44 44) u108 108),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z676,(R Z4550 u96 96),Z676,Z676⟩,⟨(R u90 Z1435 90),(R (R Z5369 u86 86) u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2503 u108 108),Z6902,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R Z4835 u120 120),Z922,Z922⟩,⟨Z1813,(R Z5741 u96 96),Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z7200,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z268,(R Z4006 u96 96),Z268,Z268⟩,⟨(R u24 Z1088 24),(R Z5044 u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2063,(R (R Z6083 u44 44) u108 108),Z2063,Z2063⟩,⟨(R u122 (R u90 Z3006 90) 122),(R (R Z7469 u44 44) u108 108),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4270 u86 86) u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R Z5266 u96 96),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2338,Z6512,Z2338,Z2338⟩,⟨(R u63 Z3237 63),(R (R Z7782 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z717,(R (R Z4606 u38 38) u102 102),Z717,Z717⟩,⟨Z1499,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3741,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z966,(R (R Z4871 u38 38) u102 102),Z966,Z966⟩,⟨(R u68 Z1863 68),(R Z5780 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2774 u38 38),Z7254,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z4084,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1174,(R Z5091 u96 96),Z1174,Z1174⟩,⟨Z2113,Z6194,Z2113,Z2113⟩,⟨(R u127 Z3063 127),(R (R Z7647 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4312 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1363,(R Z5307 u120 120),Z1363,Z1363⟩,⟨Z2367,Z6580,Z2367,Z2367⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z745 79),Z4672,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u90 Z1533 90),(R Z5443 u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2548 49),(R (R Z7022 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3810,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u68 Z1006 68),(R Z4937 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1977,(R (R Z5801 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z7336,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u68 Z386 68),(R (R Z4154 u38 38) u102 102),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u24 Z1193 24),Z5166,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6228,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u63 Z3127 63),Z7694,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u68 Z608 68),Z4476,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1402,(R Z5348 u86 86),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6655 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z762 15),(R Z4724 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1659,(R Z5606 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2610 49),(R (R Z7113 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4791 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R (R (R Z5719 u38 38) u96 96) u102 102),Z1765,Z1765⟩,⟨Z2673,Z7170,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1075,(R Z5010 u96 96),Z1075,Z1075⟩,⟨Z2036,Z5843,Z2036,Z2036⟩,⟨(R u113 Z2955 113),Z7434,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,Z4228,Z459,Z459⟩,⟨(R Z1260 u26 26),(R Z5244 u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2240 u108 108),Z6428,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3210 122),Z7751,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z691,Z4574,Z691,Z691⟩,⟨Z1452,(R Z5374 u86 86),Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6908,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z937,(R (R (R Z4850 u38 38) u96 96) u102 102),Z937,Z937⟩,⟨Z1818,(R (R Z5751 u96 96) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2727 113),Z7229,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4016 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1092 24),(R Z5062 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2078 u102 102),Z6110,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u122 (R u90 Z3010 90) 122),(R (R Z7481 u44 44) u108 108),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨Z512,(R Z4276 u86 86),Z512,Z512⟩,⟨(R u122 (R u90 Z1329 90) 122),(R (R Z5277 u38 38) u102 102),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2345,Z6540,Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z7794,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,(R (R Z4620 u38 38) u102 102),Z721,Z721⟩,⟨Z1504,(R (R Z5400 u86 86) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6990,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3760,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z971 24),(R Z4886 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1893 u38 38),(R Z5787 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2778 u38 38),Z7263,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z4098,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R (R Z5118 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2125,Z6203,Z2125,Z2125⟩,⟨Z3089,Z7664,Z3089,Z3089⟩⟩,⟨⟨Z565,(R (R Z4336 u38 38) u102 102),Z565,Z565⟩,⟨Z1375,(R (R Z5316 u86 86) u96 96),Z1375,Z1375⟩,⟨Z2381,Z6608,Z2381,Z2381⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z749 79),Z4692,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1553,(R (R Z5461 u96 96) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2570 113),Z7034,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3828,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1018 u88 88),(R (R (R Z4943 u38 38) u86 86) u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2002,(R (R Z5805 u38 38) u102 102),Z2002,Z2002⟩,⟨(R u127 Z2852 127),Z7350,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4172,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u24 Z1197 24),(R Z5196 u86 86),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u122 Z2172 122),(R (R Z6274 u44 44) u108 108),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3151 127),Z7702,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4502 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1412,(R (R Z5352 u86 86) u96 96),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6676 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3320⟩,⟨⟨(R u15 Z766 15),Z4738,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5620 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R Z4752 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1712,(R Z5647 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z7139,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u68 Z189 68),Z3858,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1044,(R Z4950 u86 86),Z1044,Z1044⟩,⟨Z2015,(R (R Z5810 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u24 Z2878 24),Z7380,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4192 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u24 Z1202 24),(R Z5201 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2189,Z6312,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z7718 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4524 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1422 90),(R Z5361 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2475 u44 44),(R (R Z6683 u44 44) u108 108),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z887,(R Z4797 u86 86),Z887,Z887⟩,⟨Z1783,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1783,Z1783⟩,⟨(R Z2695 u120 120),Z7190,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1081,(R (R Z5021 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2047,(R Z5860 u120 120),Z2047,Z2047⟩,⟨(R u122 Z2997 122),Z7446,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4244 u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1268 90),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2304,Z6472,Z2304,Z2304⟩,⟨(R u122 Z3221 122),(R (R Z7760 u44 44) u108 108),(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z704,(R (R Z4592 u38 38) u102 102),Z704,Z704⟩,⟨Z1471,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6925,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3719,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z948,(R Z4855 u96 96),Z948,Z948⟩,⟨(R (R Z1843 u4 4) u44 44),(R (R Z5757 u38 38) u102 102),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2739 113),Z7240,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4054,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,(R Z5078 u86 86),Z1129,Z1129⟩,⟨Z2084,(R (R Z6151 u44 44) u108 108),Z2084,Z2084⟩,⟨(R u63 Z3037 63),(R (R Z7600 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4292 u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u122 (R u90 Z1334 90) 122),Z5286,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2352,(R (R Z6552 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u127 Z3253 127),(R (R Z7825 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4640 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1515,(R (R Z5412 u86 86) u120 120),Z1515,Z1515⟩,⟨(R u113 Z2539 113),Z6999,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,(R Z4902 u120 120),Z979,Z979⟩,⟨Z1912,(R (R (R Z5793 u38 38) u102 102) u120 120),Z1912,Z1912⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z7278 u44 44) u108 108),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4112 u120 120),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1186 24),(R (R Z5148 u38 38) u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2135,(R (R Z6215 u44 44) u108 108),Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R (R Z7678 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4426 u96 96),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1390,(R (R Z5324 u86 86) u120 120),Z1390,Z1390⟩,⟨(R Z2395 u102 102),Z6619,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z754 79),Z4704,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5503 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z7063 u44 44) u108 108),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z810 u96 96),(R Z4773 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1736,(R (R (R Z5708 u38 38) u96 96) u102 102),Z1736,Z1736⟩,⟨Z2665,Z7152,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z193 68),Z3862,(R u68 Z193 68),(R u68 Z193 68)⟩,⟨Z1063,(R Z4988 u120 120),Z1063,Z1063⟩,⟨Z2024,(R (R (R Z5815 u38 38) u102 102) u120 120),Z2024,Z2024⟩,⟨(R u49 Z2930 49),(R (R Z7390 u44 44) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4208,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1207 24),(R (R Z5205 u86 86) u120 120),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z2214 u44 44),(R (R Z6331 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3186,(R (R Z7725 u44 44) u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4544 u96 96) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1429,(R (R Z5366 u86 86) u96 96),Z1429,Z1429⟩,⟨(R Z2479 u44 44),Z6898,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z905 90),Z4811,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1808,(R (R Z5735 u96 96) u120 120),Z1808,Z1808⟩,⟨(R Z2699 u120 120),Z7195,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z247,(R Z3988 u86 86),Z247,Z247⟩,⟨Z1085,Z5030,Z1085,Z1085⟩,⟨(R Z2051 u38 38),Z6036,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u122 Z3003 122),Z7454,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z496,(R Z4264 u86 86),Z496,Z496⟩,⟨(R u90 Z1319 90),(R Z5263 u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2326,Z6487,Z2326,Z2326⟩,⟨(R u63 Z3233 63),(R (R Z7777 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z714,(R (R Z4600 u38 38) u102 102),Z714,Z714⟩,⟨Z1495,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,Z4863,Z961,Z961⟩,⟨(R u68 Z1854 68),Z5770,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2750,Z7249,Z2750,Z2750⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4060 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1167,(R (R Z5085 u86 86) u120 120),Z1167,Z1167⟩,⟨Z2109,Z6164,Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R (R Z7638 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4302 u86 86) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1344,(R Z5300 u120 120),Z1344,Z1344⟩,⟨Z2360,Z6559,Z2360,Z2360⟩,⟨(R u127 Z3257 127),(R (R Z7835 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4660,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1525 u26 26),(R Z5417 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2544 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3795,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u24 Z988 24),(R Z4926 u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1920 u102 102),(R (R Z5797 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z7290,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z373 24),Z4144,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R u24 Z1190 24),(R (R Z5159 u38 38) u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2145,Z6223,Z2145,Z2145⟩,⟨(R u122 Z3110 122),Z7688,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u68 Z599 68),(R Z4458 u120 120),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1399,(R (R (R Z5343 u38 38) u86 86) u102 102),Z1399,Z1399⟩,⟨(R Z2399 u102 102),(R (R Z6636 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z759 15),Z4716,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u24 Z1623 24),(R Z5598 u96 96),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2595 49),Z7079,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4788 u86 86) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1761 u102 102),(R Z5715 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2669,(R (R Z7158 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),(R Z5004 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2029,Z5826,Z2029,Z2029⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7429 u44 44) u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z450 65),Z4216,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1256 u26 26),Z5212,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2236 u108 108),Z6408,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3200 u58 58),Z7739,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z688,(R (R Z4554 u38 38) u102 102),Z688,Z688⟩,⟨(R u90 Z1436 90),(R (R (R Z5370 u86 86) u96 96) u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2504,Z6905,Z2504,Z2504⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,Z4836,Z923,Z923⟩,⟨Z1814,(R Z5745 u96 96),Z1814,Z1814⟩,⟨(R u49 Z2707 49),(R (R Z7222 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4008 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1089 24),Z5049,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2065,(R (R Z6084 u44 44) u108 108),Z2065,Z2065⟩,⟨(R u122 (R u90 Z3007 90) 122),Z7471,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4271 u86 86) u96 96),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1325 90),(R Z5267 u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2342,(R (R Z6514 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u63 Z3239 63),Z7783,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z718,(R (R Z4608 u38 38) u102 102),Z718,Z718⟩,⟨Z1500,(R Z5393 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6979,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,(R (R Z4872 u38 38) u102 102),Z967,Z967⟩,⟨(R Z1865 u108 108),Z5781,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2775,Z7255,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4086 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R (R Z5093 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2116,Z6196,Z2116,Z2116⟩,⟨Z3068,Z7653,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z555 79),Z4320,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1364,(R Z5310 u120 120),Z1364,Z1364⟩,⟨Z2375,(R (R Z6582 u44 44) u108 108),Z2375,Z2375⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z746 79),Z4676,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1536,(R Z5454 u96 96),Z1536,Z1536⟩,⟨(R u49 Z2551 49),Z7023,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3813,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u68 Z1010 68),(R Z4939 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1978,(R (R Z5802 u38 38) u102 102),Z1978,Z1978⟩,⟨(R u127 Z2847 127),(R (R Z7338 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u68 Z390 68),(R (R Z4156 u38 38) u102 102),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u24 Z1194 24),Z5178,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u122 Z2168 122),Z6236,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u63 Z3128 63),Z7695,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4478 u38 38) u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1403,(R (R Z5349 u86 86) u120 120),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6656 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u15 Z763 15),(R Z4728 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5608 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z7114,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4792 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1770,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1770,Z1770⟩,⟨Z2688,Z7176,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z225 65),Z3879,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1077 24),(R (R Z5012 u38 38) u102 102),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2037,Z5853,Z2037,Z2037⟩,⟨(R u113 Z2958 113),Z7437,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z463,Z4232,Z463,Z463⟩,⟨(R u90 Z1262 90),Z5245,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2241,(R (R Z6430 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u122 Z3214 122),Z7752,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z693,(R Z4578 u120 120),Z693,Z693⟩,⟨Z1453,(R Z5378 u86 86),Z1453,Z1453⟩,⟨(R u49 Z2511 49),Z6910,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z938,(R Z4851 u96 96),Z938,Z938⟩,⟨Z1819,(R (R Z5753 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u113 Z2731 113),(R (R Z7233 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z273 u38 38),Z4018,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1093,(R Z5070 u120 120),Z1093,Z1093⟩,⟨(R (R Z2079 u102 102) u120 120),Z6112,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u122 Z3012 122),Z7486,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R (R Z5279 u38 38) u102 102),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2347,Z6548,Z2347,Z2347⟩,⟨(R u127 Z3249 127),Z7801,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,Z4632,Z722,Z722⟩,⟨Z1508,(R Z5404 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2535 113),Z6994,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3761,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z972,Z4889,Z972,Z972⟩,⟨(R Z1894 u38 38),(R (R Z5789 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z7267 u44 44) u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z4100,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1181,(R Z5124 u120 120),Z1181,Z1181⟩,⟨Z2130,Z6204,Z2130,Z2130⟩,⟨(R (R Z3092 u44 44) u58 58),(R (R Z7668 u44 44) u108 108),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨Z568,Z4340,Z568,Z568⟩,⟨Z1376,(R Z5317 u86 86),Z1376,Z1376⟩,⟨Z2384,(R (R Z6610 u44 44) u108 108),Z2384,Z2384⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z750 79),Z4694,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5462 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2571 113),(R (R Z7048 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3829,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1023,(R Z4944 u86 86),Z1023,Z1023⟩,⟨Z2003,(R (R Z5806 u38 38) u102 102),Z2003,Z2003⟩,⟨(R Z2855 u120 120),(R (R Z7357 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z406,Z4176,Z406,Z406⟩,⟨(R u24 Z1198 24),(R (R Z5197 u86 86) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u122 Z2179 122),(R (R Z6276 u44 44) u108 108),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3152 127),(R (R Z7707 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4504 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1413,(R Z5353 u86 86),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6678 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3321⟩,⟨⟨(R u15 Z767 15),(R Z4740 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5622 u38 38) u102 102) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z7124,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z789 79),(R Z4757 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1733 u38 38),(R Z5650 u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2647,(R (R Z7140 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u68 Z190 68),Z3859,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨Z1045,(R Z4955 u96 96),Z1045,Z1045⟩,⟨Z2016,(R (R (R Z5811 u38 38) u102 102) u120 120),Z2016,Z2016⟩,⟨Z2880,Z7381,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1203 24),(R Z5202 u86 86),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2210 u44 44),Z6320,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3164 127),Z7719,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4530 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1423 90),(R (R Z5363 u86 86) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2476 u44 44),(R (R Z6684 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3343⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z888 u26 26),(R Z4802 u96 96),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1788,(R Z5726 u96 96),Z1788,Z1788⟩,⟨(R Z2696 u120 120),Z7191,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3938 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1082,(R (R Z5023 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2048,Z5864,Z2048,Z2048⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R Z7448 u44 44) u108 108),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨Z486,Z4252,Z486,Z486⟩,⟨Z1273,(R Z5260 u96 96),Z1273,Z1273⟩,⟨Z2315,(R (R Z6474 u44 44) u108 108),Z2315,Z2315⟩,⟨(R u122 Z3222 122),(R (R Z7761 u44 44) u108 108),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z705,(R (R Z4594 u38 38) u102 102),Z705,Z705⟩,⟨Z1481,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R (R Z6927 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z949,(R (R Z4856 u96 96) u120 120),Z949,Z949⟩,⟨(R (R Z1844 u4 4) u44 44),(R (R (R Z5758 u38 38) u102 102) u120 120),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u113 Z2743 113),Z7241,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4056,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1130 24),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2096,(R (R Z6152 u44 44) u108 108),Z2096,Z2096⟩,⟨(R u127 Z3050 127),(R (R Z7613 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4296 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1335 90),Z5287,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2354,Z6556,Z2354,Z2354⟩,⟨(R u127 Z3254 127),Z7830,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4652,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1516,(R Z5413 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2540 113),Z7002,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z981 24),(R Z4905 u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1913,(R (R Z5794 u38 38) u102 102),Z1913,Z1913⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7283 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,⟨(R u24 Z1187 24),Z5151,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2136,(R (R Z6216 u44 44) u108 108),Z2136,Z2136⟩,⟨(R (R Z3097 u44 44) u58 58),(R (R Z7679 u44 44) u108 108),(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4434 u38 38) u102 102),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1392,(R Z5325 u86 86),Z1392,Z1392⟩,⟨(R Z2396 u102 102),Z6623,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z755 79),Z4708,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5506 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z7066,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4781 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1737 u38 38),(R Z5709 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2666,(R (R Z7153 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z1064,Z4989,Z1064,Z1064⟩,⟨Z2025,Z5817,Z2025,Z2025⟩,⟨(R u49 Z2932 49),Z7395,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4210 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1208 24),(R Z5206 u86 86),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2229,(R (R Z6332 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3197,Z7730,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),(R Z4546 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1430,(R (R Z5367 u86 86) u96 96),Z1430,Z1430⟩,⟨(R Z2501 u108 108),Z6899,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u86 86),(R Z4827 u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1809,(R Z5738 u96 96),Z1809,Z1809⟩,⟨Z2700,(R (R Z7197 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z249,Z3992,Z249,Z249⟩,⟨Z1086,(R Z5033 u120 120),Z1086,Z1086⟩,⟨(R Z2053 u38 38),Z6044,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z7456 u44 44) u108 108),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4268 u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z5264 u96 96),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2327,Z6496,Z2327,Z2327⟩,⟨(R u63 Z3234 63),Z7779,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,(R (R Z4602 u38 38) u102 102),Z715,Z715⟩,⟨Z1496,(R (R (R (R Z5387 u38 38) u86 86) u102 102) u120 120),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6944,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,(R Z4865 u120 120),Z964,Z964⟩,⟨(R u68 Z1857 68),Z5778,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,Z7250,Z2753,Z2753⟩⟩,⟨⟨Z300,Z4072,Z300,Z300⟩,⟨Z1168,(R Z5086 u86 86),Z1168,Z1168⟩,⟨Z2110,Z6174,Z2110,Z2110⟩,⟨(R u127 Z3061 127),Z7640,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4306 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1349,(R Z5304 u120 120),Z1349,Z1349⟩,⟨Z2361,Z6563,Z2361,Z2361⟩,⟨(R u127 Z3258 127),(R (R Z7846 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4664 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1526 u26 26),(R (R Z5434 u38 38) u102 102),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2545 49),Z7019,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3799,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u68 Z999 68),(R Z4934 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1922 u102 102),(R (R Z5798 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R (R Z7302 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4146 u96 96),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u24 Z1191 24),(R (R Z5160 u38 38) u102 102),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2154,Z6226,Z2154,Z2154⟩,⟨(R u122 Z3112 122),Z7690,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u68 Z602 68),(R Z4460 u120 120),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1400,(R Z5345 u86 86),Z1400,Z1400⟩,⟨(R Z2400 u102 102),Z6648,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z760 15),Z4720,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u24 Z1624 24),(R Z5601 u96 96),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2597 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4789 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1762,(R (R (R Z5717 u38 38) u96 96) u102 102),Z1762,Z1762⟩,⟨Z2670,(R (R Z7163 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),(R Z5006 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2030,Z5827,Z2030,Z2030⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7431,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4220 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1257 u26 26),(R Z5219 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2237 u108 108),Z6412,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3203 u58 58),(R (R Z7743 u44 44) u108 108),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z689,(R (R Z4556 u38 38) u102 102),Z689,Z689⟩,⟨Z1440,(R (R Z5371 u86 86) u96 96),Z1440,Z1440⟩,⟨(R Z2505 u108 108),Z6906,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R Z4846 u120 120),Z934,Z934⟩,⟨Z1815,(R (R Z5747 u96 96) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2718 49),Z7225,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4012,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1090 24),(R Z5054 u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2074,Z6096,Z2074,Z2074⟩,⟨(R u122 Z3008 122),Z7472,(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4272 u86 86) u96 96),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1326 90),(R (R Z5268 u38 38) u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2343,(R (R Z6516 u44 44) u108 108),Z2343,Z2343⟩,⟨(R u63 Z3242 63),Z7784,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z719,(R (R (R Z4610 u38 38) u102 102) u120 120),Z719,Z719⟩,⟨Z1502,(R (R Z5394 u86 86) u120 120),Z1502,Z1502⟩,⟨(R u113 Z2532 113),Z6980,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3488⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3758,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z969,(R (R (R Z4873 u38 38) u102 102) u120 120),Z969,Z969⟩,⟨Z1871,Z5782,Z1871,Z1871⟩,⟨(R Z2776 u38 38),(R (R Z7260 u44 44) u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4088 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),Z5101,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,Z6198,Z2121,Z2121⟩,⟨Z3071,(R (R Z7655 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z556 79),(R Z4326 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1366,(R Z5314 u86 86),Z1366,Z1366⟩,⟨Z2377,(R (R Z6583 u44 44) u108 108),Z2377,Z2377⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z747 79),(R Z4682 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u90 Z1545 90),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2568 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3817,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u68 Z1012 68),(R (R Z4941 u86 86) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1981,(R (R Z5803 u38 38) u102 102),Z1981,Z1981⟩,⟨(R u127 Z2849 127),Z7340,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u68 Z392 68),Z4160,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u24 Z1195 24),(R Z5193 u86 86),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2169,Z6260,Z2169,Z2169⟩,⟨(R u63 Z3136 63),Z7698,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z618,(R (R Z4480 u38 38) u102 102),Z618,Z618⟩,⟨Z1404,(R Z5350 u86 86),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6668,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3317⟩,⟨⟨(R u15 Z764 15),(R Z4735 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5612,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z7115,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z4793 u86 86),Z864,Z864⟩,⟨Z1771,(R (R (R Z5721 u38 38) u96 96) u102 102),Z1771,Z1771⟩,⟨Z2689,(R (R Z7183 u44 44) u108 108),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1078 24),Z5015,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2038,(R Z5854 u120 120),Z2038,Z2038⟩,⟨(R u122 Z2992 122),(R (R Z7439 u44 44) u108 108),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z472,Z4236,Z472,Z472⟩,⟨(R u90 Z1264 90),(R Z5247 u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,(R (R Z6431 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u122 Z3215 122),(R (R Z7754 u44 44) u108 108),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z694,(R Z4580 u120 120),Z694,Z694⟩,⟨Z1454,(R (R Z5379 u86 86) u120 120),Z1454,Z1454⟩,⟨(R u49 Z2514 49),(R (R Z6912 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z939,(R Z4852 u96 96),Z939,Z939⟩,⟨Z1821,(R (R Z5754 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2732 113),Z7235,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z275,Z4034,Z275,Z275⟩,⟨Z1094,(R Z5073 u86 86),Z1094,Z1094⟩,⟨(R (R Z2080 u102 102) u120 120),Z6136,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3018,(R (R Z7573 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1331 90),(R (R Z5281 u38 38) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2348,(R (R Z6549 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z7820,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,Z4634,Z723,Z723⟩,⟨Z1509,(R (R Z5405 u86 86) u120 120),Z1509,Z1509⟩,⟨(R u113 Z2536 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3762,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z974,(R Z4891 u120 120),Z974,Z974⟩,⟨(R Z1896 u38 38),(R (R Z5790 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z7273 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4104,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1183 24),Z5126,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2131,Z6212,Z2131,Z2131⟩,⟨(R Z3093 u58 58),Z7670,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z577,Z4352,Z577,Z577⟩,⟨Z1381,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1381,Z1381⟩,⟨Z2386,(R (R Z6611 u44 44) u108 108),Z2386,Z2386⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z751 79),Z4696,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5470 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z7049,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3560⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3830,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1025,(R Z4946 u86 86),Z1025,Z1025⟩,⟨Z2004,(R (R Z5807 u38 38) u102 102),Z2004,Z2004⟩,⟨Z2871,Z7359,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z411 1),(R Z4180 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1199 24),(R Z5198 u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u122 Z2181 122),Z6298,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3153 127),(R (R Z7713 u44 44) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4514 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1414,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6679 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3324⟩,⟨⟨(R u15 Z768 15),Z4746,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5626,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z7125,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z791 79),(R Z4768 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1734 u38 38),(R (R Z5660 u96 96) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2658,Z7146,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z191 68),Z3860,(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1046,(R Z4963 u120 120),Z1046,Z1046⟩,⟨Z2019,(R (R Z5813 u38 38) u102 102),Z2019,Z2019⟩,⟨Z2912,(R (R Z7383 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z4202,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1204 24),(R Z5203 u86 86),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2211 u44 44),Z6328,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z7723 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4538 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1424 90),(R (R (R (R Z5364 u38 38) u86 86) u96 96) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2477 u44 44),Z6696,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z889 u26 26),Z4809,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1796,(R (R Z5729 u96 96) u120 120),Z1796,Z1796⟩,⟨Z2697,Z7192,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z238 65),Z3984,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1083,(R (R Z5024 u38 38) u102 102),Z1083,Z1083⟩,⟨Z2049,(R Z5866 u120 120),Z2049,Z2049⟩,⟨(R u122 (R u90 Z3001 90) 122),Z7450,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4254 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1287,(R Z5261 u96 96),Z1287,Z1287⟩,⟨Z2318,(R (R Z6475 u44 44) u108 108),Z2318,Z2318⟩,⟨Z3223,Z7766,Z3223,Z3223⟩⟩,⟨⟨Z710,(R (R Z4596 u38 38) u102 102),Z710,Z710⟩,⟨Z1490,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2525 113),Z6929,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z950,(R Z4857 u96 96),Z950,Z950⟩,⟨(R u68 Z1848 68),(R (R Z5759 u38 38) u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2744 113),(R (R Z7243 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4058 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1132 24),(R Z5082 u86 86),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2107,Z6158,Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R (R Z7623 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4298 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1341,(R Z5289 u120 120),Z1341,Z1341⟩,⟨Z2355,Z6557,Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R (R Z7833 u44 44) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4656,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1520,(R (R Z5415 u86 86) u120 120),Z1520,Z1520⟩,⟨Z2541,Z7006,Z2541,Z2541⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z983 24),(R Z4921 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1918 u102 102),(R (R Z5795 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R Z7284 u44 44) u108 108),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4128 u86 86),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u24 Z1188 24),(R (R Z5157 u38 38) u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2141,Z6220,Z2141,Z2141⟩,⟨(R u122 Z3099 122),(R (R Z7680 u44 44) u108 108),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4436 u38 38) u102 102),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1393,(R (R Z5341 u86 86) u96 96),Z1393,Z1393⟩,⟨Z2397,Z6624,Z2397,Z2397⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z757 79),(R Z4710 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5591,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2577 113),(R (R Z7077 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4784 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1759 u102 102),(R Z5711 u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2667,Z7155,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1065,(R Z5002 u96 96),Z1065,Z1065⟩,⟨Z2027,Z5824,Z2027,Z2027⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7424,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4212 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,(R Z5207 u86 86),Z1235,Z1235⟩,⟨Z2230,Z6336,Z2230,Z2230⟩,⟨(R Z3198 u58 58),Z7735,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z671,(R Z4548 u96 96),Z671,Z671⟩,⟨(R u90 Z1434 90),(R (R Z5368 u86 86) u96 96),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2502 u108 108),Z6901,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3380⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨Z917,Z4833,Z917,Z917⟩,⟨Z1812,(R (R Z5740 u96 96) u120 120),Z1812,Z1812⟩,⟨(R u49 Z2705 49),Z7199,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z261,Z4000,Z261,Z261⟩,⟨(R u24 Z1087 24),Z5042,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2061,(R (R Z6082 u44 44) u108 108),Z2061,Z2061⟩,⟨(R u122 Z3005 122),Z7459,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z498,(R (R Z4269 u86 86) u96 96),Z498,Z498⟩,⟨(R u122 (R u90 Z1323 90) 122),(R (R Z5265 u96 96) u120 120),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2328,Z6504,Z2328,Z2328⟩,⟨(R u63 Z3235 63),Z7780,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z716,(R (R Z4604 u38 38) u102 102),Z716,Z716⟩,⟨Z1497,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R (R Z6966 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z965,(R (R Z4869 u38 38) u102 102),Z965,Z965⟩,⟨(R u68 Z1860 68),Z5779,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2768,(R (R Z7252 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z308 15),(R Z4078 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1171,Z5090,Z1171,Z1171⟩,⟨Z2112,Z6184,Z2112,Z2112⟩,⟨(R u127 Z3062 127),Z7645,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4308 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1350,Z5305,Z1350,Z1350⟩,⟨Z2364,Z6564,Z2364,Z2364⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z744 79),Z4668,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u90 Z1532 90),Z5436,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),Z7020,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3800,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u68 Z1004 68),Z4935,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1923,(R (R (R Z5799 u38 38) u102 102) u120 120),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R (R Z7327 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u68 Z380 68),Z4152,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u24 Z1192 24),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6227,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R Z3122 u108 108),(R (R Z7692 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u68 Z605 68),(R Z4470 u96 96),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1401,(R Z5346 u86 86),Z1401,Z1401⟩,⟨Z2401,(R (R Z6654 u44 44) u108 108),Z2401,Z2401⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z761 15),(R Z4722 u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1629,(R (R Z5605 u96 96) u120 120),Z1629,Z1629⟩,⟨(R u49 Z2598 49),Z7105,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u102 102),(R (R (R Z5718 u38 38) u96 96) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2671,(R (R Z7165 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R (R Z5009 u96 96) u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2035,(R Z5835 u120 120),Z2035,Z2035⟩,⟨(R u113 Z2952 113),Z7432,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,Z4224,Z455,Z455⟩,⟨(R Z1259 u26 26),(R Z5236 u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2238 u108 108),Z6416,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u122 Z3208 122),(R (R Z7749 u44 44) u108 108),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z690,Z4572,Z690,Z690⟩,⟨Z1447,(R (R (R Z5373 u38 38) u86 86) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2509 49),Z6907,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z936,(R Z4849 u96 96),Z936,Z936⟩,⟨Z1817,(R (R Z5750 u96 96) u120 120),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z7227,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4014 u38 38) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1091 24),(R Z5057 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6108,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u122 (R u90 Z3009 90) 122),(R (R Z7480 u44 44) u108 108),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨Z507,(R Z4274 u86 86),Z507,Z507⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5274 u120 120),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2344,Z6520,Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R (R Z7788 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z720,(R (R (R Z4612 u38 38) u102 102) u120 120),Z720,Z720⟩,⟨Z1503,(R Z5395 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R (R Z6987 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,(R Z4880 u120 120),Z970,Z970⟩,⟨(R Z1892 u38 38),(R Z5786 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2777 u38 38),Z7262,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z4092,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R Z5116 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2122,Z6202,Z2122,Z2122⟩,⟨Z3080,(R (R Z7662 u44 44) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z557 79),(R Z4328 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1369,(R Z5315 u86 86),Z1369,Z1369⟩,⟨Z2378,(R (R Z6584 u44 44) u108 108),Z2378,Z2378⟩,Z3264⟩,⟨⟨(R u79 Z748 79),(R Z4684 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5460 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z7029 u44 44) u108 108),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3555⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3823,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u68 Z1016 68),(R Z4942 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2001,(R (R (R Z5804 u38 38) u102 102) u120 120),Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R (R Z7348 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u68 Z397 68),Z4164,(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u24 Z1196 24),(R Z5195 u86 86),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u122 Z2170 122),Z6268,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u63 Z3140 63),(R (R Z7700 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4492,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1411,(R Z5351 u86 86),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6674 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3318⟩,⟨⟨(R u15 Z765 15),Z4736,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5614 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z7116,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u26 26),(R Z4795 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1772,(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),Z1772,Z1772⟩,⟨Z2693,Z7185,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1079 24),Z5016,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2039,Z5855,Z2039,Z2039⟩,⟨(R u122 Z2994 122),Z7441,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R Z480 u26 26),Z4240,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1265 90),(R Z5255 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,(R (R Z6432 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u122 Z3216 122),Z7755,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z695,Z4588,Z695,Z695⟩,⟨Z1455,(R Z5380 u86 86),Z1455,Z1455⟩,⟨(R u49 Z2515 49),Z6914,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3716,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z940,(R Z4853 u96 96),Z940,Z940⟩,⟨Z1824,(R (R Z5755 u38 38) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2733 113),Z7236,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z284,(R Z4038 u120 120),Z284,Z284⟩,⟨Z1095,(R Z5075 u86 86),Z1095,Z1095⟩,⟨(R Z2081 u120 120),Z6144,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 Z3024 63),(R (R Z7583 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4282 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u122 (R u90 Z1332 90) 122),(R (R (R Z5282 u38 38) u102 102) u120 120),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2349,(R (R Z6550 u44 44) u108 108),Z2349,Z2349⟩,⟨(R u127 Z3251 127),(R (R Z7823 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4636,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1510,(R Z5406 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z6997,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z975 24),(R Z4898 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1897,(R (R Z5791 u38 38) u102 102),Z1897,Z1897⟩,⟨(R (R Z2801 u86 86) u120 120),Z7275,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z4108,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1184 24),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2133,(R (R Z6213 u44 44) u108 108),Z2133,Z2133⟩,⟨(R (R Z3094 u44 44) u58 58),Z7671,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4358 u120 120),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1388,(R Z5320 u86 86),Z1388,Z1388⟩,⟨Z2387,(R (R Z6612 u44 44) u108 108),Z2387,Z2387⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z752 79),(R Z4698 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5478 u38 38) u102 102) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),Z7050,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3831,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1027,(R Z4948 u86 86),Z1027,Z1027⟩,⟨Z2009,(R (R (R Z5808 u38 38) u102 102) u120 120),Z2009,Z2009⟩,⟨(R u24 Z2872 24),Z7363,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z414 1),Z4188,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1200 24),(R (R (R Z5199 u38 38) u86 86) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u122 Z2182 122),Z6300,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3154 127),Z7715,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1415 u26 26),(R Z5356 u86 86),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6680 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3326⟩,⟨⟨(R u79 Z785 79),(R Z4748 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5638,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23332 ok23332)
