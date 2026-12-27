import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s39569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 103366441533496) (lf 57349)) (node (lf 1319067) (lf 1008901984982138926) (lf 1319067) (lf 1319067)) (node (lf 11953940559313576148996) (lf 8855446045267516456984) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 9298276037806919712880) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731907717) (lf 3260743) (lf 7305793459875714990136) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 1135017065582231587) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120959836651660) (lf 963870381587218476) (lf 120959836651660) (lf 120959836651660)) (node (lf 8855513644349823500462) (lf 13557555274) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 7852236821) (lf 819734300642869264) (lf 7852236821) (lf 7852236821)) (node (lf 12617996332616565440534) (lf 9298239972726016966702) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872496543863466164280) (lf 6936642379230459625480) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393353) (lf 1080953530968047640) (lf 12416393353) (lf 12416393353)) (node (lf 9224227823600260169882) (lf 9298167898639304491024) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980386013) (lf 8265105220901695832128) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 7305793435686459179020) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335431) (lf 3473695) (lf 134153036005436) (lf 1335431)) (node (lf 2214830105) (lf 981884785264377910) (lf 2214830105) (lf 2214830105)) (node (lf 113812943986823) (lf 8264925057125391384604) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835915977) (lf 1044909887320743944) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624254603) (lf 3424599) (lf 990895279363031100) (lf 13624254603)) (node (lf 11068532865973856059404) (lf 1008926176385433690) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998018190) (lf 927851479636181036) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332435) (lf 16375513183) (lf 8255332435) (lf 8255332435))) (node (node (lf 1677893651) (lf 3441023) (lf 1677893651) (lf 1677893651)) (node (lf 135801968418983) (lf 8855220860888101011472) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430052505) (lf 8855364996966898057270) (lf 14430052505) (lf 14430052505)) (node (lf 8389615731) (lf 765686710691774472) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111123) (lf 927831143905607708) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 900803493190008856) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 8855365006862502707272) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 6936723450620822208532) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3506479) (lf 15570141288) (lf 10000343173)) (node (lf 15100813465) (lf 1080966176089964602) (lf 15100813465) (lf 15100813465)) (node (lf 4899528713) (lf 7600959364060951412764) (lf 4899528713) (lf 4899528713)) (node (lf 7315742763) (lf 1004396185324437524) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537246859) (lf 3514795) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 1117024662070427760) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271053890682896) (lf 1117012562409111596) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 13724936103172250681444) (lf 1004418177973239864) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838675991) (lf 864780748316999696) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023577) (lf 9297996761853464100880) (lf 66524816023577) (lf 66524816023577)) (node (lf 50033349713947) (lf 7600959380553625829434) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 891787500258377736) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736230924) (lf 102265520603180) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 532543) (lf 7600878297068635340824) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 9298276015816687157320) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 8560199058696801173524) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 9002839863767970807850) (lf 13355835527)) (node (lf 11745419399) (lf 1116999922857476160) (lf 11745419399) (lf 11745419399)) (node (lf 1663051) (lf 8855419025868775440412) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 12819185706) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222791) (lf 3260781) (lf 11745222791) (lf 11745222791)) (node (lf 133602945163411) (lf 8855121781696298680336) (lf 133602945163411) (lf 133602945163411)) (node (lf 2007251) (lf 8265006131814288850990) (lf 2007251) (lf 2007251)) (node (lf 16712130791) (lf 1099000917913403462) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 1135014318145765392) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665770) (lf 7896134284241535614992) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057693) (lf 9298167921729048674362) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 103363488743436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117288054694580748428) (lf 136350381572140) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559201) (lf 8855337958876459368472) (lf 12953559201) (lf 12953559201)) (node (lf 7852564549) (lf 9150566962934502342742) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 101166478721066) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3490073) (lf 115461069619256) (lf 548869)) (node (lf 1826977) (lf 1116988376039227438) (lf 1826977) (lf 1826977)) (node (lf 15369576645) (lf 9298239960631389061144) (lf 15369576645) (lf 15369576645)) (node (lf 15503777959) (lf 1004379691844468744) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490069641) (lf 3244363) (lf 891813888537444408) (lf 13490069641)) (node (lf 129205167055019) (lf 1008919577168183374) (lf 129205167055019) (lf 129205167055019)) (node (lf 14765555852) (lf 864793387331960876) (lf 14765555852) (lf 14765555852)) (node (lf 7584211049) (lf 14093639762) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570453523) (lf 3187075) (lf 5570453523) (lf 5570453523)) (node (lf 1387172460931514388) (lf 927820693310373904) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 16577650899) (lf 7600923349557583544374) (lf 16577650899) (lf 16577650899)) (node (lf 136905775554745) (lf 666607518889443336) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1946378251) (lf 1134996726496591896) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026781) (lf 702645107706527768) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810589) (lf 8855419045659984740416) (lf 1810589) (lf 1810589)) (node (lf 2105567) (lf 93468420816916) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3309863) (lf 127556503011396) (lf 1597579)) (node (lf 2214797329) (lf 1080963977066709046) (lf 2214797329) (lf 2214797329)) (node (lf 127007486173319) (lf 9150404801462079504412) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789388489) (lf 1004384090159480844) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624369291) (lf 3391835) (lf 8560181070686570725444) (lf 13624369291)) (node (lf 61026049810471) (lf 1117012567442522202) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302198289) (lf 1080973869248479276) (lf 5302198289) (lf 5302198289)) (node (lf 16443662547) (lf 828755796300333098) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321931657363) (lf 95668450910254) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 7379517363785671557136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843353) (lf 8265123229802647207990) (lf 1843353) (lf 1843353)) (node (lf 8255332443) (lf 8560117987306438590472) (lf 8255332443) (lf 8255332443))) (node (node (lf 8043618171440365453450) (lf 1008895937198424092) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 1080947480969183256) (lf 8389107741) (lf 8389107741)) (node (lf 17248821409) (lf 8265105225299742343240) (lf 17248821409) (lf 17248821409)) (node (lf 8658067521) (lf 765693307761541140) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 6936741474914936373286) (lf 13221666949)) (node (lf 8265006124671490523280) (lf 900825489529700416) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 57729259970569) (lf 9150485866255372320796) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 860290892853379092) (lf 16846250187) (lf 16846250187))) (node (node (lf 10537246853) (lf 3228003) (lf 10537246853) (lf 10537246853)) (node (lf 12953444497) (lf 1135043458626453624) (lf 12953444497) (lf 12953444497)) (node (lf 12470512451469747699730) (lf 1135030259721961516) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028069) (lf 1098983325056270396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282175639) (lf 927831143100301328) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 8043645186436697161744) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439179) (lf 9150485882748046737466) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 1044909887589253128) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230797) (lf 109962102112300) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581247) (lf 9297978751853001097240) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 9150548944137946316878) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 1044916484659019796) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7305658333200028598407) (lf 3506497) (lf 1044928579286925354) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 927851487487967304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 9150593952646429409308) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 12348547128) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (node (lf 1089971177395601554) (lf 6420169578360718196752) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810629) (lf 9150485876150976970798) (lf 1810629) (lf 1810629)) (node (lf 16577880247) (lf 1044950569250971730) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598984) (lf 783715955561054232) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103916399648939) (lf 9150512881256066826256) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101305051) (lf 7600959383852160712768) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606779068) (lf 127552744914956) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8117414157133615890572) (lf 819750800632234030) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545760) (lf 8265069170114444247064) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134155989721284) (lf 9298167937122211463254) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293449) (lf 111062083518506) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 134152767569976) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 878304194132918326) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 900805692213264412) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820872) (lf 14966390792) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 2885787659) (lf 3178833) (lf 1044936275868319800) (lf 2885787659)) (node (lf 1053937981793255562) (lf 1135020368882270286) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 100949364644899552838074382) (lf 1135009369000722476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577380161132323242088) (lf 14967079004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 1080943082922672144) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 9298023804341949300790) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 101164197019656) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107127819) (lf 783715955829489692) (lf 6107127819) (lf 6107127819)) (node (lf 8389107771) (lf 8043483061248158040088) (lf 8389107771) (lf 8389107771)) (node (lf 794719) (lf 9150593972437638709312) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 107762072190996) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3375405) (lf 13288439878) (lf 1089541)) (node (lf 6509830161) (lf 1135014320695902262) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 8855274910680699322396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241481) (lf 1004403881369075724) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957888523) (lf 3277149) (lf 9003056051943247773766) (lf 24740957888523)) (node (lf 11745452199) (lf 1080987066810892384) (lf 11745452199) (lf 11745452199)) (node (lf 7584096329) (lf 1008919572671741996) (lf 7584096329) (lf 7584096329)) (node (lf 16846315731) (lf 846774592856358962) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537345173) (lf 878287698908119056) (lf 10537345173) (lf 10537345173)) (node (lf 3825655833) (lf 9150404794865009737744) (lf 3825655833) (lf 3825655833)) (node (lf 16711950537) (lf 9298167919530025418806) (lf 16711950537) (lf 16711950537)) (node (lf 16980599003) (lf 8117414143935113560072) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 1080971123422527516) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 7600842268271616311320) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 8855419050058031251528) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 6936804515414115024916) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 846767996659007526) (lf 2617319431)) (node (lf 1368227) (lf 963877535526600768) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 8855364982673246896156) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712109) (lf 1004418175557320724) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5301739535) (lf 3178857) (lf 5301739535) (lf 5301739535)) (node (lf 1974417) (lf 6715299469142098378768) (lf 1974417) (lf 1974417)) (node (lf 14430134419) (lf 8264961095818015064110) (lf 14430134419) (lf 14430134419)) (node (lf 1135043461982863588) (lf 1004418178778546244) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159239) (lf 981891930814890000) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184537) (lf 9298023783451228373008) (lf 136902151184537) (lf 136902151184537)) (node (lf 8191345281055680184474) (lf 8855364999165921312826) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 6789068428839538032652) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914654638221) (lf 119857706909740) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 7600923333064909127704) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 9298140911126400680014) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 103365233573926) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 9002857882564526833714) (lf 40133852274697)) (node (lf 12416508041) (lf 1008916278633300040) (lf 12416508041) (lf 12416508041)) (node (lf 14698504331) (lf 9298275991627431346204) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 12617244732) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3825623061) (lf 7600761199080276983824) (lf 3825623061) (lf 3825623061)) (node (lf 1613973) (lf 8265105211006091182126) (lf 1613973) (lf 1613973)) (node (lf 9150697582724241866934) (lf 120953527591004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893321) (lf 864780748853870616) (lf 10268893321) (lf 10268893321)) (node (lf 138001394393259) (lf 8855401004873196158992) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 9150485886046581620800) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 6936741460621285212172) (lf 1056887) (lf 1056887))) (node (node (lf 516129) (lf 878307492130979886) (lf 516129) (lf 516129)) (node (lf 680003) (lf 8043744270026546003992) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 9150593986731289870426) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 11409391658) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 115461338054716) (lf 1335429)) (node (lf 1564815) (lf 900827140072210486) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 1008892084880769052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860028488) (lf 891817738707189768) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5033517067) (lf 3162451) (lf 882808888305942588) (lf 5033517067)) (node (lf 59927477723179) (lf 1080981571400237142) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 1008911876090232876) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 1564780) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 3539325) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 7379481334988652527632) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040023) (lf 8855337975369133785142) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 120955406614536) (lf 17249018041) (lf 17249018041))) (node (node (lf 10537361547) (lf 864780749122306076) (lf 10537361547) (lf 10537361547)) (node (lf 4362575917) (lf 9297861658262689251352) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 9298276011418640646208) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 120956211920916) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 127557442535506) (lf 1409392645)) (node (lf 12953329821) (lf 900827140340645946) (lf 12953329821) (lf 12953329821)) (node (lf 4899528773) (lf 8265006121918684200988) (lf 4899528773) (lf 4899528773)) (node (lf 16712016073) (lf 12819005460) (lf 16712016073) (lf 16712016073))) (node (node (lf 9887652990688889487364) (lf 3408225) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452263) (lf 1117015865977405536) (lf 16040452263) (lf 16040452263)) (node (lf 1513271053890732104) (lf 1008923970718318636) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 2007157) (lf 1004410481391730744) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 819744752043212816) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 8043618164838932889616) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867253129368) (lf 7600923351756606799930) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16846250203) (lf 8117450172732132589576) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127537679366701088780) (lf 1135014318951071772) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898730652) (lf 9150368770466037219352) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 9150593976835685220424) (lf 1925349) (lf 1925349)) (node (lf 17249050865) (lf 9002857866071852417044) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10134560903) (lf 3473723) (lf 6936804527508742930474) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 1008913531800387648) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012101) (lf 8265105201110486532124) (lf 15638012101) (lf 15638012101)) (node (lf 68726792429613) (lf 1099000914557960212) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745239183) (lf 3342697) (lf 11745239183) (lf 11745239183)) (node (lf 3959873587) (lf 7600743184681767469072) (lf 3959873587) (lf 3959873587)) (node (lf 133605361344659) (lf 8264979110216524578862) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 945864779774967878) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 1080971122617221136) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 8265042144118633463824) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 8265123232001670463546) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 91268860657676) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572181645) (lf 131948911886371) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601568) (lf 9298023787849274884120) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852597349) (lf 9150666037728258162766) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 127554489745446) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143287027277828) (lf 3342661) (lf 8117414170323392626744) (lf 9740205143287027277828)) (node (lf 127555698213000) (lf 1080973872671359048) (lf 127555698213000) (lf 127555698213000)) (node (lf 13624713357) (lf 1080959575597105196) (lf 13624713357) (lf 13624713357)) (node (lf 16040943791) (lf 14966882372) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 3252619) (lf 9731940489) (lf 9731940489)) (node (lf 7852154901) (lf 8855139796094808195088) (lf 7852154901) (lf 7852154901)) (node (lf 16443285653) (lf 8855446057362144362542) (lf 16443285653) (lf 16443285653)) (node (lf 66528306077753) (lf 6272523563778688778248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876937) (lf 927848735823216664) (lf 10268876937) (lf 10268876937)) (node (lf 7010609527555859234970) (lf 9150566924451595370512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 8855365002464456196160) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 8117396131735627300876) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 900827139535339566) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 8265123213309972791320) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 9298276025712291807322) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 107764085456946) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 107764488110136) (lf 90117)) (node (lf 1319063) (lf 1008913530592428078) (lf 1319063) (lf 1319063)) (node (lf 11953940559313576148996) (lf 9150593950447406153752) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 1826879) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268778629) (lf 3293511) (lf 8560172056890246201400) (lf 10268778629)) (node (lf 90068884532266470469812234) (lf 1135017068199903304) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13557596300) (lf 1008906378532012076) (lf 13557596300) (lf 13557596300)) (node (lf 1974385) (lf 13556768842) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3473785) (lf 3422724115) (lf 3422724115)) (node (lf 1387172460931514418) (lf 837748699420786704) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 12618104422856248672278) (lf 9298276001523035996206) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 7231790284410349322248) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6789122479188201341064) (lf 1080971123154092056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 9150666003643397701648) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 8855401031261475225664) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 8117450174931155845132) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3490079) (lf 108864805060676) (lf 1597575)) (node (lf 2214830097) (lf 981891933365026870) (lf 2214830097) (lf 2214830097)) (node (lf 118210990497927) (lf 8855220867485170778140) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016103) (lf 122604674187272) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476787339) (lf 3490135) (lf 1044938474891575356) (lf 11476787339)) (node (lf 1351139265865949196) (lf 1080983768276009050) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 8781650092016033906830) (lf 963880277192015916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 16376389748) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946329107) (lf 3473791) (lf 1946329107) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 9150368766067990708240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711868569) (lf 9150512902146787754038) (lf 16711868569) (lf 16711868569)) (node (lf 8389615723) (lf 6936804508817045258248) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 981874339434151964) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 927825091356885016) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695200) (lf 9150512912042392404040) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 8560036929110215540756) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 134155988795496) (lf 13221568645)) (node (lf 12953329809) (lf 1116994973108994106) (lf 12953329809) (lf 12953329809)) (node (lf 57729259986953) (lf 8043681221830785957916) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 1004400583371014164) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321394720901) (lf 3539297) (lf 86321394720901) (lf 86321394720901)) (node (lf 1581231) (lf 1135039058432458864) (lf 1581231) (lf 1581231)) (node (lf 1728595) (lf 1135026961187029036) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1044936275599810616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 878307490117713936) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 7379562399781945344016) (lf 12953526455) (lf 12953526455)) (node (lf 67626072694811) (lf 7896107285733515526202) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732019293) (lf 9002902895471056437256) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86322065875085) (lf 107214866432044) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 8264961083723387158552) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 8043744299713359953998) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 8560235087493820203028) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 846770195682263082) (lf 11208417415)) (node (lf 15503581351) (lf 1135012670153392192) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519692063694914) (lf 9150566931048665137180) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 14966669354) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892706439) (lf 3342701) (lf 13892706439) (lf 13892706439)) (node (lf 133603213598867) (lf 9150269686876188377104) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728661) (lf 7896107279136445759534) (lf 1728661) (lf 1728661)) (node (lf 16712130775) (lf 1044946171204460618) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 734172511369134104) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 94905178124558541550665754) (lf 8043708236831480463376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846489067610) (lf 9150666026733141884986) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153060609606975708) (lf 107761535320076) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8117414157133615939732) (lf 136352529055788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17248559293) (lf 9150485864056349065240) (lf 17248559293) (lf 17248559293)) (node (lf 16443580645) (lf 9298140915524447191126) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 103365502009386) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 90119) (lf 3522841) (lf 120958627840056) (lf 90119)) (node (lf 1269911) (lf 1135002774548742190) (lf 1269911) (lf 1269911)) (node (lf 13490495621) (lf 9298275989428408090648) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266164902) (lf 1004384089891045384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490135177) (lf 3293515) (lf 909828287046959160) (lf 13490135177)) (node (lf 129204361715851) (lf 1008919579315667022) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 900822184887795756) (lf 1695823) (lf 1695823)) (node (lf 70926084186217) (lf 14966997074) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 963849490866208784) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 8265006136212335362102) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 91268592222216) (lf 16712130793) (lf 16712130793))) (node (node (lf 3959660571) (lf 1135014318682636312) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 6420169582758764707864) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353181) (lf 9150566950839874437184) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 97866467393556) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335443) (lf 3326247) (lf 13154222148) (lf 1335443)) (node (lf 4362346521) (lf 1080971125167358006) (lf 4362346521) (lf 4362346521)) (node (lf 127008023044231) (lf 7084387479601361141788) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175145189) (lf 12818939916) (lf 16175145189) (lf 16175145189))) (node (node (lf 13624500363) (lf 3490139) (lf 891820485607211076) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 1135026963804553306) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7584096335) (lf 1117002666804314156) (lf 7584096335) (lf 7584096335)) (node (lf 16443662515) (lf 1004403883382341674) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876947) (lf 734170311808974864) (lf 10268876947) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 8043600150440423374864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040009) (lf 9298140897932261146678) (lf 2040009) (lf 2040009)) (node (lf 8255135803) (lf 828737105475076104) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 1008892084880957468) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 1116976278525018136) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564941984) (lf 8855401035659521736776) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 6789203541226405904404) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 882786900221427845) (lf 3408183) (lf 6936804525309719674918) (lf 882786900221427845)) (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 7047028745) (lf 9298059818845317169180) (lf 7047028745) (lf 7047028745)) (node (lf 16846250155) (lf 1004410478975811604) (lf 16846250155) (lf 16846250155))) (node (node (lf 702640716170477700) (lf 3260771) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174669969) (lf 5756068777307456864272) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 1117024657037197356) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980582645) (lf 891820484734795844) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429659287) (lf 927848735286345744) (lf 14429659287) (lf 14429659287)) (node (lf 16711622839) (lf 8265006115321614434320) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139083) (lf 9298059835337991585850) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 9003056017858387312648) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730843) (lf 109964249595948) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 8264979098121896673304) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 9298122896727891165262) (lf 1925315) (lf 1925315)) (node (lf 9482761497348356702400) (lf 93469628776486) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1122313) (lf 3522881) (lf 6936804531906789441586) (lf 1122313)) (node (lf 1515687) (lf 981894680869027912) (lf 1515687) (lf 1515687)) (node (lf 15772278987) (lf 9298167905236374257692) (lf 15772278987) (lf 15772278987)) (node (lf 7449960527) (lf 12819300408) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973577) (lf 3441009) (lf 1140973577) (lf 1140973577)) (node (lf 1089973376418857106) (lf 6862891436130552741904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2007261) (lf 9298059828740921819182) (lf 2007261) (lf 2007261)) (node (lf 16577781975) (lf 122609640243282) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345582600) (lf 819744752580083736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399648923) (lf 9298086833846011674640) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 8043681241621995257920) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054572732) (lf 9396125708) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 270363) (lf 878301994572759086) (lf 270363) (lf 270363)) (node (lf 565315) (lf 8855364980474223640600) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 9150666042126304673878) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 115460130095146) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 107764756545596) (lf 1106053)) (node (lf 1237135) (lf 864791194952532022) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 927827290380140572) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282160193960349040712) (lf 1004396184519131144) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033271307) (lf 3211601) (lf 1098979471933669432) (lf 5033271307)) (node (lf 1053944578863022218) (lf 981902379597906006) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405532717255) (lf 900825483422728236) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194345) (lf 15570821224) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1116971880478507024) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 7600959378354602573878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114409) (lf 103363220307976) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107389979) (lf 819744752848519196) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 8264843990133075312664) (lf 33539064438813) (lf 33539064438813)) (node (lf 778331) (lf 9298167925027583557696) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 108861583835156) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3391789) (lf 134153707094086) (lf 872488965)) (node (lf 6510092321) (lf 864793393975787578) (lf 6510092321) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 7379562406379015110684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 882782499154460684) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 24740152582149) (lf 3293533) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452175) (lf 1080987063388209219) (lf 11745452175) (lf 11745452175)) (node (lf 6510157841) (lf 1080977167783411756) (lf 6510157841) (lf 6510157841)) (node (lf 16846315699) (lf 1004410480989077554) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876933) (lf 89619861700624) (lf 10268876933) (lf 10268876933)) (node (lf 8120639543) (lf 9297978747454954586128) (lf 8120639543) (lf 8120639543)) (node (lf 15101141145) (lf 9150666024534118629430) (lf 15101141145) (lf 15101141145)) (node (lf 16980598971) (lf 8560136001704948105224) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 1116982328255512604) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 8043564126041450856472) (lf 139101174472861) (lf 139101174472861)) (node (lf 942187) (lf 9150566955237920948296) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 8117396136133673811988) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 7305793449980110340134) (lf 4764803079)) (node (lf 1400995) (lf 981890282822516800) (lf 1400995) (lf 1400995)) (node (lf 15638012103) (lf 9150512887853136592924) (lf 15638012103) (lf 15638012103)) (node (lf 68726792478765) (lf 990873288056496148) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5301985295) (lf 3211625) (lf 5301985295) (lf 5301985295)) (node (lf 16174817425) (lf 6862873421732043227152) (lf 16174817425) (lf 16174817425)) (node (lf 16309248211) (lf 8855256906177794457646) (lf 16309248211) (lf 16309248211)) (node (lf 2023543) (lf 990899676537126980) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 1008895936393117712) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 7600959357463881646096) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 9150512904345811009594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 7231790286609372577804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682637) (lf 119859854393388) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 8265006119719660945432) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8929278100447367282850) (lf 8855446074954330406990) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 107763280150566) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9739988966106397196292) (lf 3227973) (lf 7231970454783723536440) (lf 9739988966106397196292)) (node (lf 1515657) (lf 1008916274136809539) (lf 1515657) (lf 1515657)) (node (lf 15772246155) (lf 837765192095219756) (lf 15772246155) (lf 15772246155)) (node (lf 16175194319) (lf 14966816828) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 3178869) (lf 9731956877) (lf 9731956877)) (node (lf 7852204083) (lf 7895909104260166680592) (lf 7852204083) (lf 7852204083)) (node (lf 2007189) (lf 8855401021365870575662) (lf 2007189) (lf 2007189)) (node (lf 2039929) (lf 127550597431391) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 878307490654584856) (lf 12416393367) (lf 12416393367)) (node (lf 138001394393243) (lf 9298122862643030704144) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853149) (lf 9298059838636526469184) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 6936777489418304241676) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 900815587817930787) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 8265105198911463276568) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 9298167939321234718810) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 134151828045866) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 120958896275516) (lf 1597573)) (node (lf 1826959) (lf 927841589735833654) (lf 1826959) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 1080949679992438812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 1004413776705437704) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9597722763) (lf 3227987) (lf 8560181066288524214332) (lf 9597722763)) (node (lf 59926403964941) (lf 1117010368419266646) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998051014) (lf 1080969471201902636) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 884831) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 3359103) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 7600842263873569800208) (lf 135802102669491) (lf 135802102669491)) (node (lf 1761433) (lf 9150485880549023481910) (lf 1761433) (lf 1761433)) (node (lf 16712016057) (lf 127552476479496) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550643867) (lf 878307490923020316) (lf 12550643867) (lf 12550643867)) (node (lf 4362575901) (lf 783709901133545496) (lf 4362575901) (lf 4362575901)) (node (lf 1827035) (lf 7896134315027861192776) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 127553281785876) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 127558113624156) (lf 4630618117)) (node (lf 15100813469) (lf 927843788759089210) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 8855301932278463594524) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 9932890132) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452239) (lf 1135030262339436640) (lf 16040452239) (lf 16040452239)) (node (lf 1513262256589701136) (lf 1080981565829988396) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 68727597867123) (lf 1004411580903374904) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677910035) (lf 878301992559493136) (lf 1677910035) (lf 1677910035)) (node (lf 4362543129) (lf 8264979093723850162192) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 8043645209526441345082) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 8560172030501967134728) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280084) (lf 95668450738220) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 9297942723055982067736) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 9298167929425630068808) (lf 1990885) (lf 1990885)) (node (lf 17249050849) (lf 8117450179329202356244) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208302727) (lf 3506491) (lf 7453313361573549899818) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 1080969474624847936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 8855401011470265925660) (lf 13490495625) (lf 13490495625)) (node (lf 13429788193594314408036) (lf 11140587558) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892722831) (lf 3178861) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319406406267060242) (lf 7895891089861657165840) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8929206034056095482002) (lf 8855274920576303972398) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 1004418178912763974) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 1116982327450206224) (lf 13745439023113) (lf 13745439023113)) (node (lf 67623924949035) (lf 8855337954478412857360) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 8855419042361449857082) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067049149) (lf 93467883945996) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730837) (lf 131952334995500) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705568800) (lf 7600959361861928157208) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 9298239990318203011150) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 11140956198) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9731907719) (lf 3162439) (lf 8560136028093227171896) (lf 9731907719)) (node (lf 1400875) (lf 1080973869248479299) (lf 1400875) (lf 1400875)) (node (lf 14832722061) (lf 1135002771930857516) (lf 14832722061) (lf 14832722061)) (node (lf 16040911055) (lf 13289119814) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 3375481) (lf 10805715085) (lf 10805715085)) (node (lf 4094107669) (lf 9150287701274697891856) (lf 4094107669) (lf 4094107669)) (node (lf 1098999269451923604) (lf 9150593962542034059310) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872528070710259515496) (lf 6936606350433440595976) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416393365) (lf 963859940656201752) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 9298140877041540218896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843421) (lf 9150512907644345892928) (lf 1843421) (lf 1843421)) (node (lf 974959) (lf 828739304498331660) (lf 974959) (lf 974959))) (node (node (lf 778263) (lf 927837191689322542) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 8855419023669752184856) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 9150666047623862812768) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 127555295051826) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 108863999754296) (lf 155653)) (node (lf 1319055) (lf 1080959579020197934) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 9298167903037351002136) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 107764958093380) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 3162443) (lf 882806689282687032) (lf 13490004101)) (node (lf 90068884532267569981440010) (lf 1135017065582231619) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14765605004) (lf 1080963973643681836) (lf 14765605004) (lf 14765605004)) (node (lf 62129856946281) (lf 14966931530) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 3506553) (lf 5570207763) (lf 5570207763)) (node (lf 11363716799950966112276) (lf 864770297587662864) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12618104422856248573974) (lf 7379535399074901999670) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 8117233999950018412552) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1269787) (lf 1116982327987077144) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 9298239956233342550032) (lf 4362575931) (lf 4362575931)) (node (lf 139103322218653) (lf 9298122889031309770816) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 990868891083964428) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3522847) (lf 111063828348996) (lf 1204363)) (node (lf 4362346525) (lf 1008906383028650038) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 7379517370382741323804) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 1099000913752653832) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 3539287) (lf 9003056046445689634876) (lf 13624270987)) (node (lf 1433647) (lf 1080983770423492698) (lf 1433647) (lf 1433647)) (node (lf 6510207049) (lf 981894675969933356) (lf 6510207049) (lf 6510207049)) (node (lf 16577896691) (lf 1004403883113906214) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946361877) (lf 3506559) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925158) (lf 9297942718657935556624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843401) (lf 8265105215404137693238) (lf 1843401) (lf 1843401)) (node (lf 8389615707) (lf 7231952413996934955016) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 981891931620196380) (lf 14698111115) (lf 14698111115)) (node (lf 4094009373) (lf 981868287690637336) (lf 4094009373) (lf 4094009373)) (node (lf 17248821469) (lf 9298086864632337252424) (lf 17248821469) (lf 17248821469)) (node (lf 8658067569) (lf 6567806583544469602324) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000375941) (lf 3391797) (lf 16375513196) (lf 10000375941)) (node (lf 15100813457) (lf 1135009371618508858) (lf 15100813457) (lf 15100813457)) (node (lf 7047028805) (lf 8265042150715703230492) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 860288693830090772) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940485) (lf 3162467) (lf 9731940485) (lf 9731940485)) (node (lf 1433745) (lf 1135039060579942512) (lf 1433745) (lf 1433745)) (node (lf 63228026216531) (lf 1080987063388209196) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114419) (lf 122607895412792) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268893331) (lf 900809545336029200) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 7600923328666862616592) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357961242) (lf 8265042167208377647162) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 8560280116893024223240) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 103914386186389) (lf 105564055535660) (lf 103914386186389) (lf 103914386186389)) (node (lf 516151) (lf 8855256894083166552088) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 8265105228598277226574) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 8560280123490093989908) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 7305793452179133595690) (lf 13355901063)) (node (lf 12282290311) (lf 1135014321366990912) (lf 12282290311) (lf 12282290311)) (node (lf 12175328513094792527882) (lf 9298140883638609985564) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 12819251250) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3285391) (lf 13892968591) (lf 13892968591)) (node (lf 837769598262853778) (lf 9297843639466133225488) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16443400389) (lf 8265042160611307880494) (lf 16443400389) (lf 16443400389)) (node (lf 16712130743) (lf 122609103372362) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 89620398571544) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 8265069165716397735952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846489067548) (lf 9298239979323086733370) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1153060609606975676) (lf 108861046964236) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8117414157133615939724) (lf 138549404860460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526433) (lf 9298059816646293913624) (lf 12953526433) (lf 12953526433)) (node (lf 15638241477) (lf 8855446079352376918102) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 107763548586026) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155655) (lf 3244315) (lf 127555697705016) (lf 155655)) (node (lf 1269903) (lf 1135014320159031342) (lf 1269903) (lf 1269903)) (node (lf 1876165) (lf 837755296490553372) (lf 1876165) (lf 1876165)) (node (lf 1908841) (lf 12818907144) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 3342667) (lf 990893080339775544) (lf 7379382255801213173892)) (node (lf 837765199679471754) (lf 1080977171206242382) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 1008908577555300396) (lf 5302214727) (lf 5302214727)) (node (lf 7584194665) (lf 14765514844) (lf 7584194665) (lf 7584194665))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 981863889644126224) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430036119) (lf 8855301946572114755638) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 93467615510536) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107144219) (lf 89620667007004) (lf 6107144219) (lf 6107144219)) (node (lf 4094124077) (lf 7084252369413516525592) (lf 4094124077) (lf 4094124077)) (node (lf 16980353181) (lf 9298140903429819285568) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 101165002326036) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3162411) (lf 134153572876356) (lf 1597587)) (node (lf 6509830169) (lf 1116992774085738550) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 7379535384781250838556) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899593) (lf 9396019212) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 3195229) (lf 8560280150977884684358) (lf 1155085)) (node (lf 11142328850567594852366) (lf 1135026965952036954) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510206993) (lf 1135017065582231596) (lf 6510206993) (lf 6510206993)) (node (lf 16577880275) (lf 1044928579018416170) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 878285499884830736) (lf 10537312403) (lf 10537312403)) (node (lf 1515577) (lf 8264961079325340647440) (lf 1515577) (lf 1515577)) (node (lf 1646745) (lf 8855446061760190873654) (lf 1646745) (lf 1646745)) (node (lf 16980599027) (lf 7231970428395444469768) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237069845) (lf 1008913529384468508) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557187741) (lf 1134990677302935576) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 9298122893429356281928) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 6936777493816350752788) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3424567) (lf 8560118003799113007142) (lf 1105927)) (node (lf 352291) (lf 927847087293972544) (lf 352291) (lf 352291)) (node (lf 13490512069) (lf 8043708243428550230044) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 1004411578487455764) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3309923) (lf 1171471) (lf 1171471)) (node (lf 1581201) (lf 684626311150501904) (lf 1581201) (lf 1581201)) (node (lf 14698602707) (lf 1135039055815114796) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 909834883244310596) (lf 16712114405) (lf 16712114405))) (node (node (lf 12282159251) (lf 963859940119330832) (lf 12282159251) (lf 12282159251)) (node (lf 12953526425) (lf 8855301925681393827856) (lf 12953526425) (lf 12953526425)) (node (lf 120410684874907) (lf 7896134307331279798330) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329235005) (lf 1098953083654602760) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223348365) (lf 113260637044780) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 8855274908481676066840) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 8265123242996786741326) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 97867675353126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13745036271623) (lf 3547567) (lf 9002839868166017318962) (lf 13745036271623)) (node (lf 1368201) (lf 981894683016511560) (lf 1368201) (lf 1368201)) (node (lf 13893197963) (lf 9150666010240467468316) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 14966784056) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (node (lf 8929061901273685835922) (lf 7084252365015470014480) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810581) (lf 8265069182209072152622) (lf 1810581) (lf 1810581)) (node (lf 16577781943) (lf 1099000918718709842) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 878301993096364056) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393267) (lf 8043744265628499492880) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977949) (lf 8265042170506912530496) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204125884) (lf 134149814779916) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270359) (lf 837765199141748782) (lf 270359) (lf 270359)) (node (lf 581699) (lf 9150512885654113337368) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 9298239994716249522262) (lf 7449944167) (lf 7449944167)) (node (lf 3178765) (lf 120957688315946) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 108864268189756) (lf 1138821)) (node (lf 1564823) (lf 878307492667850806) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768226848834) (lf 963856087935975452) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196222757368004680) (lf 1004400582565707784) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 2885804043) (lf 3244369) (lf 7305793462074738245692) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 1008923975214694486) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 113813078204559) (lf 927847081589604396) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248952553) (lf 15571083368) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1134986279256424464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843415) (lf 8043681236124437119030) (lf 1843415) (lf 1843415)) (node (lf 16712114361) (lf 107761266884616) (lf 16712114361) (lf 16712114361))) (node (node (lf 85232590957988797898440714) (lf 878301993364799516) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860077) (lf 8855139800492854706200) (lf 68723570860077) (lf 68723570860077)) (node (lf 778327) (lf 9150666030031676768320) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 111060607123476) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3457325) (lf 127556905664586) (lf 1409359877)) (node (lf 10805813401) (lf 878307492936286266) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 7600923335263932383260) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 990868890009985036) (lf 16712081641) (lf 16712081641))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452267) (lf 1080987068958376032) (lf 16040452267) (lf 16040452267)) (node (lf 7583899665) (lf 1117005965339246636) (lf 7583899665) (lf 7583899665)) (node (lf 16309182643) (lf 1099000916571226162) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 107212047745040) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558553) (lf 7379535378184181071888) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711950489) (lf 9298276005921082507318) (lf 16711950489) (lf 16711950489)) (node (lf 16846315739) (lf 9002857859474782650376) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 1116999920441557020) (lf 51131384569869) (lf 51131384569869)) (node (lf 105565801365660) (lf 8264925054926368129048) (lf 105565801365660) (lf 105565801365660)) (node (lf 106994141370981130044981282) (lf 9298140907827865796680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 9002839851673342902292) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 6789203553321033809962) (lf 4765048839)) (node (lf 1466531) (lf 981891934036115520) (lf 1466531) (lf 1466531)) (node (lf 13490512009) (lf 9298086840443081441308) (lf 13490512009) (lf 13490512009)) (node (lf 62129722662957) (lf 1044916484390510612) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731956875) (lf 3228009) (lf 9731956875) (lf 9731956875)) (node (lf 131954281660560) (lf 7084234350616960499728) (lf 131954281660560) (lf 131954281660560)) (node (lf 14698569875) (lf 9150404811357684154414) (lf 14698569875) (lf 14698569875)) (node (lf 8121147507) (lf 1044942872669577284) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429905047) (lf 1008913528579162128) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780440) (lf 7896107262643771342864) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 9224371956933029609626) (lf 9298086856935755857978) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 8559955859918876213260) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719763613) (lf 123156241842220) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806492703664705601592) (lf 8855301930079440338968) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 9150593980134220103758) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 108862791794726) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205138888510980100) (lf 3260741) (lf 7305757431078695960632) (lf 9740205138888510980100)) (node (lf 1908921) (lf 1008916280780783688) (lf 1908921) (lf 1908921)) (node (lf 8634058124478159274122) (lf 900815587817930796) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 13154902084) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3277173) (lf 9731956873) (lf 9731956873)) (node (lf 4094058517) (lf 8043483056850111528976) (lf 4094058517) (lf 4094058517)) (node (lf 14832672917) (lf 8265123225404600696878) (lf 14832672917) (lf 14832672917)) (node (lf 66528440393833) (lf 5460866824533992112136) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88520954912905) (lf 900809545872900120) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 8265123208911926280208) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353243) (lf 7896134310629814681664) (lf 16980353243) (lf 16980353243)) (node (lf 1056863) (lf 9002812825677532119052) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 900815593925050414) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 8855401009271242670104) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 9150666044325327929434) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 101167015591986) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 127555966140476) (lf 1138823)) (node (lf 8191210140627507527822) (lf 963870386754863158) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 1116978477548273692) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 945830694914506760) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403029131) (lf 3277139) (lf 891816087560699964) (lf 10403029131)) (node (lf 59927477723149) (lf 1135024766928781398) (lf 59927477723149) (lf 59927477723149)) (node (lf 999912930287337614) (lf 1116998268757737516) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 1826924) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 8043564121643404345360) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950551) (lf 9298059833138968330294) (lf 16711950551) (lf 16711950551)) (node (lf 9445854497302812360888) (lf 9127690248) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698127515) (lf 900809546141335580) (lf 14698127515) (lf 14698127515)) (node (lf 8389140541) (lf 819738698689380376) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 8043708267617806041160) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 9932996628) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 14764834908) (lf 4630683653)) (node (lf 10805780625) (lf 981886984287633466) (lf 10805780625) (lf 10805780625)) (node (lf 40136939708425) (lf 9150449837458353291292) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 14966489108) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 3473761) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 1135030264486920288) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271052682723344) (lf 1008926169741606956) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 68727597867109) (lf 1004413779926663224) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1677910023) (lf 837759150552727568) (lf 1677910023) (lf 1677910023)) (node (lf 8120705081) (lf 8855274904083629555728) (lf 8120705081) (lf 8120705081)) (node (lf 51133398278219) (lf 8265006138411358617658) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 8117459179931387346952) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280076) (lf 100066497314860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150198940) (lf 7084369463003828371480) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 9150666034429723279432) (lf 1876163) (lf 1876163)) (node (lf 17249050817) (lf 8560172037099036901396) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355786375) (lf 3522875) (lf 7748461266753439596586) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 1080971125838446656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638012041) (lf 9298122869240100470812) (lf 15638012041) (lf 15638012041)) (node (lf 13429734148749317144620) (lf 12819152934) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222795) (lf 3195245) (lf 11745222795) (lf 11745222795)) (node (lf 102816619585683) (lf 8043465042451602014224) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810643) (lf 9150422825756193669166) (lf 1810643) (lf 1810643)) (node (lf 7986667575) (lf 990900776048754758) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301641) (lf 1116999919636250640) (lf 31337759301641) (lf 31337759301641)) (node (lf 67623924883483) (lf 9150485859658302554128) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555816989) (lf 8855446063959214129210) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 97865930522636) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730829) (lf 131948912074796) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953559225) (lf 8043681219631762702360) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 8265123247394833252438) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 134151559610406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10268778631) (lf 3211591) (lf 846777892263657528) (lf 10268778631)) (node (lf 32438747504683) (lf 1080973874818842696) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832672909) (lf 864791188308672556) (lf 14832672909) (lf 14832672909)) (node (lf 16040911023) (lf 13288333382) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 3408249) (lf 10805715081) (lf 10805715081)) (node (lf 7852236857) (lf 9297861653864642740240) (lf 7852236857) (lf 7852236857)) (node (lf 1761367) (lf 9298167915131978907694) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 8117197971152999383048) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805780617) (lf 963877532842246168) (lf 10805780617) (lf 10805780617)) (node (lf 9224227824150620029082) (lf 8855446040869469945872) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980386013) (lf 9298086860234290741312) (lf 16980386013) (lf 16980386013)) (node (lf 974943) (lf 9002839847275296391180) (lf 974943) (lf 974943))) (node (node (lf 516111) (lf 963865988708352046) (lf 516111) (lf 516111)) (node (lf 1459221259681833026) (lf 9150566928849641881624) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638257863) (lf 9298240000213807661152) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 11946262578) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 111063023042616) (lf 286725)) (node (lf 1564833) (lf 1080971124630487086) (lf 1564833) (lf 1564833)) (node (lf 1646789) (lf 9150666008041444212760) (lf 1646789) (lf 1646789)) (node (lf 16577781927) (lf 127556167467103) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268844169) (lf 3195211) (lf 8560181064089500958776) (lf 10268844169)) (node (lf 102816082649227) (lf 1135017070347386952) (lf 102816082649227) (lf 102816082649227)) (node (lf 120959836651660) (lf 1116992771199516716) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211053) (lf 14094426194) (lf 7584211053) (lf 7584211053))) (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (node (lf 1387172460663029780) (lf 900799095143497744) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 14430134471) (lf 7379562420672666271798) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 8559955857719852957704) (lf 16712130805) (lf 16712130805))) (node (node (lf 1946378259) (lf 1116999920173121560) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026797) (lf 9298275985030361579536) (lf 35738222026797) (lf 35738222026797)) (node (lf 2072797) (lf 8265123235300205346880) (lf 2072797) (lf 2072797)) (node (lf 2105583) (lf 91269397528596) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335435) (lf 3162407) (lf 120959433146436) (lf 1335435)) (node (lf 6509830173) (lf 1008913531129298998) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 8264961085922410414108) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 666609717040283660) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476885643) (lf 3359067) (lf 1098981670956924988) (lf 11476885643)) (node (lf 25841409253391) (lf 1117012565295038554) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948873) (lf 1008916274136809516) (lf 7583948873) (lf 7583948873)) (node (lf 16846332147) (lf 1099000915765919782) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 7084369458605781860368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040033) (lf 8855401025763917086774) (lf 2040033) (lf 2040033)) (node (lf 8389615675) (lf 7305739390291907379208) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 1008892084880695324) (lf 14698373275) (lf 14698373275)) (node (lf 8389107757) (lf 1008889885857513496) (lf 8389107757) (lf 8389107757)) (node (lf 15101304993) (lf 8043744296414825070664) (lf 15101304993) (lf 15101304993)) (node (lf 8658067553) (lf 8560054943508725055508) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 6789167522324991524902) (lf 13221601413)) (node (lf 15101075617) (lf 1135014320964337722) (lf 15101075617) (lf 15101075617)) (node (lf 4899512329) (lf 8855337961075482624028) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 1004403881905946644) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537279629) (lf 3195235) (lf 10537279629) (lf 10537279629)) (node (lf 1974447) (lf 1135043456478969976) (lf 1974447) (lf 1974447)) (node (lf 12470512453668972421186) (lf 1117015860944044076) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549875) (lf 1099000916973879352) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893319) (lf 900827137522073616) (lf 10268893319) (lf 10268893319)) (node (lf 136902151184567) (lf 7896071233846752313360) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 8855337977568157040698) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492541) (lf 990866692060708872) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 103914386186381) (lf 107215269134380) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 9150404799263056248856) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 8855401038958056620110) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 990873289130475540) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3473729) (lf 882798992701292586) (lf 13356032135)) (node (lf 15503646887) (lf 927851485340483656) (lf 15503646887) (lf 15503646887)) (node (lf 12175328519691862294538) (lf 8855446047466539712540) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 14966734898) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322978) (lf 702640709660016656) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14161584277) (lf 8855337970971087274030) (lf 14161584277) (lf 14161584277)) (node (lf 16577880279) (lf 1099000918181838922) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428896601853558792) (lf 107212584615960) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124557991190806554) (lf 8855364976076177129488) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101305051) (lf 9298276008120105762874) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345000124) (lf 120955675049996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117414155484147122316) (lf 138551552344108) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559289) (lf 7896134288639582126104) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 9150593984532266614870) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 108863060230186) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 12348915768) (lf 155659)) (node (lf 1564827) (lf 837769597188259894) (lf 1564827) (lf 1564827)) (node (lf 1613957) (lf 864776894657429532) (lf 1613957) (lf 1613957)) (node (lf 66528037642313) (lf 9127583752) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3490127) (lf 9003002001051137835064) (lf 1138699)) (node (lf 1053944579064422562) (lf 1080977173353726030) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731143) (lf 1080966172666970156) (lf 7449731143) (lf 7449731143)) (node (lf 8657969261) (lf 14764728412) (lf 8657969261) (lf 8657969261))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 1008885487811002384) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 9150449851752004452406) (lf 16577650839) (lf 16577650839)) (node (lf 17249018101) (lf 97865662087176) (lf 17249018101) (lf 17249018101))) (node (node (lf 3959644171) (lf 107212853051420) (lf 3959644171) (lf 3959644171)) (node (lf 4094124061) (lf 7379400274593406222360) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 8855446067257749012544) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 103364025614356) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 127556637229126) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 1135007172595253302) (lf 4362346513) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 8264979100320919928860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016101) (lf 14966423564) (lf 16712016101) (lf 16712016101))) (node (node (lf 24740152582155) (lf 3244381) (lf 1044943972449714246) (lf 24740152582155)) (node (lf 11142328850567594819598) (lf 1080987063388209187) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583948817) (lf 981897974504865836) (lf 7583948817) (lf 7583948817)) (node (lf 16577880243) (lf 1004403883919212594) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657349) (lf 734172510832263184) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543159) (lf 8855256889685120040976) (lf 4362543159) (lf 4362543159)) (node (lf 2039961) (lf 9150593966940080570422) (lf 2039961) (lf 2039961)) (node (lf 16980599019) (lf 7305757404690416893960) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 1080953531236483100) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 6715398552731947221016) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 8265123239698251857992) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 8560090972305744085012) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 828753598149492774) (lf 1543577607)) (node (lf 417827) (lf 927848738507571264) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 8265069172313467502620) (lf 128106595147973) (lf 128106595147973)) (node (lf 1126030764498567338) (lf 1004413777510744084) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154255887) (lf 3342691) (lf 3154255887) (lf 3154255887)) (node (lf 1974465) (lf 6420151563962208682000) (lf 1974465) (lf 1974465)) (node (lf 16309215443) (lf 1135043453861691436) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 945863680263340100) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 981874338628845584) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 9150449830861283524624) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 8265069188806141919290) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 81373255860236) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638229) (lf 117658683621420) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 7379562404179991855128) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 8855419053356566134862) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 101166210285606) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 3178821) (lf 846774593728774194) (lf 13745036271621)) (node (lf 1908903) (lf 1008916274136809507) (lf 1908903) (lf 1908903)) (node (lf 15772377291) (lf 9298239962830412316700) (lf 15772377291) (lf 15772377291)) (node (lf 16175194347) (lf 12819333180) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731785) (lf 3482023) (lf 2214731785) (lf 2214731785)) (node (lf 4094107699) (lf 7379400270195359711248) (lf 4094107699) (lf 4094107699)) (node (lf 2007237) (lf 9150512897748741242926) (lf 2007237) (lf 2007237)) (node (lf 16577650871) (lf 1044956066809110620) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 837759151089598488) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 8265105194513416765456) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810651) (lf 8855337980866691924032) (lf 1810651) (lf 1810651)) (node (lf 1056891) (lf 6936723446222775697420) (lf 1056891) (lf 1056891))) (node (node (lf 270351) (lf 864786796906020910) (lf 270351) (lf 270351)) (node (lf 614467) (lf 9298086838244058185752) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 8855446081551400173658) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 127554758180906) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 111063291478076) (lf 1204357)) (node (lf 1826967) (lf 900819991971561526) (lf 1826967) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 981870486713892892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196226605860044872) (lf 882780300131205128) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 2885902347) (lf 3260753) (lf 8560172059089269456956) (lf 2885902347)) (node (lf 33538124898317) (lf 1008923977362178134) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717199) (lf 963875879145439276) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541480) (lf 884799) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 6862972500923845558288) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761481) (lf 8265042165009354391606) (lf 1761481) (lf 1761481)) (node (lf 17249018089) (lf 108860778528776) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361555) (lf 837759151358033948) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 9150287705672744402968) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 9298239982621621616704) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 115458653700116) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3506477) (lf 13556875338) (lf 4630585349)) (node (lf 10805813393) (lf 900822190994817082) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 8043645193033766928412) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 1044912086343999500) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887580933094851559428) (lf 3375457) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745419407) (lf 1117015863829921888) (lf 11745419407) (lf 11745419407)) (node (lf 7584096273) (lf 1135020364117164076) (lf 7584096273) (lf 7584096273)) (node (lf 9224480056519836713138) (lf 860290895269298232) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702645114753925252) (lf 783715955024183312) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023607) (lf 7600896307069098344464) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711753881) (lf 7379562422871689527354) (lf 16711753881) (lf 16711753881)) (node (lf 16846315707) (lf 7305793433487435923464) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 1134996726765027356) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551351550138) (lf 8855220865286147522584) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892581) (lf 8855446071655795523656) (lf 1892581) (lf 1892581)) (node (lf 17249050873) (lf 846758101054357524) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9597689991) (lf 3440955) (lf 6936777505910978658346) (lf 9597689991)) (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 8043744272225569259548) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930605) (lf 122605479493652) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956871) (lf 3309929) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 7379382255796850196496) (lf 1466419) (lf 1466419)) (node (lf 133605361377491) (lf 7379535394676855488558) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147495) (lf 1099000917779185732) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026202252887867526) (lf 1080953530431176720) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 8043681215233716191248) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 8265105217603160948794) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 666609717912698892) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 103914386137229) (lf 123158389325868) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 9150449835259330035736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 9298167932724164952142) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 115459861659686) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205143286557491204) (lf 3293509) (lf 7453331383668640809016) (lf 9740205143286557491204)) (node (lf 1908873) (lf 1080973869248479267) (lf 1908873) (lf 1908873)) (node (lf 14832722117) (lf 1008901980485435436) (lf 14832722117) (lf 14832722117)) (node (lf 16040943823) (lf 13154115652) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 3309941) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236851) (lf 8264843985735028801552) (lf 7852236851) (lf 7852236851)) (node (lf 16443482261) (lf 8855419035764380090414) (lf 16443482261) (lf 16443482261)) (node (lf 66528440295481) (lf 76974940848136) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805780629) (lf 900827138058944536) (lf 10805780629) (lf 10805780629)) (node (lf 138001260109995) (lf 8855419019271705673744) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 8265069192104676802624) (lf 14832853149) (lf 14832853149)) (node (lf 1007735) (lf 6936804511016068513804) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 900815587818102830) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 9298122867041077215256) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 9298239996915272777818) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 103366038880306) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 12617351228) (lf 1204359)) (node (lf 1318945) (lf 963877534855512118) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 1134992876326191132) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145191) (lf 1004418174752014344) (lf 16175145191) (lf 16175145191))) (node (node (lf 11476770955) (lf 3359063) (lf 909830486070214716) (lf 11476770955)) (node (lf 1351112876580225036) (lf 1008926174237950042) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1071978770998050958) (lf 1135012667535654956) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 16376127604) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8264925050528321617936) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255833) (lf 8265069186607118663734) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 134149546344456) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 900827138327379996) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 864774695634173976) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 8265069196502723313736) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 134150351650836) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9463472261) (lf 3457327) (lf 134155183489116) (lf 9463472261)) (node (lf 12953329817) (lf 1008908582051905594) (lf 12953329817) (lf 12953329817)) (node (lf 7047028807) (lf 9298023790048298139676) (lf 7047028807) (lf 7047028807)) (node (lf 7315742795) (lf 1004393986301149204) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940491) (lf 3490145) (lf 9731940491) (lf 9731940491)) (node (lf 131403384971407) (lf 1117024659922944112) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890732048) (lf 1080983764853276716) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8389599349) (lf 945857083193573432) (lf 8389599349) (lf 8389599349))) (node (node (lf 3691192343) (lf 878304191582781456) (lf 3691192343) (lf 3691192343)) (node (lf 8120639513) (lf 9150422809263519252496) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978131) (lf 9298023806540972556346) (lf 67626206978131) (lf 67626206978131)) (node (lf 9298289549712696230074) (lf 8560181037701221892104) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663780156267462668) (lf 107214597963820) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551351550108) (lf 7379517368183718068248) (lf 138551351550108) (lf 138551351550108)) (node (lf 1876131) (lf 9298239987019668127816) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 891794097328144404) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 828755797172748330) (lf 11208351879)) (node (lf 12282355879) (lf 1116998271643877440) (lf 12282355879) (lf 12282355879)) (node (lf 1044945627757707400) (lf 8265123215508996046876) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314407980) (lf 14966636582) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892706443) (lf 3244397) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 8264825971336519286800) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728709) (lf 7379562416274619760686) (lf 1728709) (lf 1728709)) (node (lf 16712130803) (lf 1044943972181205062) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 1134996725959720976) (lf 31337759285257) (lf 31337759285257)) (node (lf 94902964506261946789871642) (lf 9298059812248247402512) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605853) (lf 9150593969139103825978) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 101164465455116) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6936696433977169445004) (lf 131954482479148) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197728441) (lf 8265042148516679974936) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 8855419057754612645974) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 97867943788586) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13490004103) (lf 3227975) (lf 9002857885863061717048) (lf 13490004103)) (node (lf 25841543503883) (lf 1117002669690388552) (lf 25841543503883) (lf 25841543503883)) (node (lf 14765605060) (lf 900819985864507436) (lf 14765605060) (lf 14765605060)) (node (lf 16040714415) (lf 14966898758) (lf 16040714415) (lf 16040714415))) (node (node (lf 720655664502898824) (lf 3424633) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204053) (lf 783705503087034384) (lf 7852204053) (lf 7852204053)) (node (lf 65426781003847) (lf 9150666020136072118318) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 81372987424776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416458905) (lf 1008913529116033048) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 9150593946049359642640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101304989) (lf 8043744292016778559552) (lf 15101304989) (lf 15101304989)) (node (lf 909407) (lf 846753703007846412) (lf 909407) (lf 909407))) (node (node (lf 86441664369572614215221262) (lf 981880387217866798) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459205866317692932) (lf 9298140881439586730008) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638257831) (lf 9298276029010826690656) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 134152364916786) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p39569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7fa0cac80d032900463ef80108fb71f6c00847d78fae00423eac7d500211f463e880108f9b1f34008436787860d9a1afc3c306bd0d8e1e1836286cb0f0c1b245458b261512281c5950a0514062ca85008a0b165428244918b2e1242233c3ef08cd118e1f7846289970fc426545a38b22168a8ccc2532331464e1199192a30f0f2c8c350ef8b3643ba8bac3c922e946061299180a2ef0f2c8bb5173818e45ca895c7b52255450e35a9142a1ff0fac87f50fd84aa43f2893c3c3224d44761f6911ca25f166c89750d18af24342160c3cf0581128e2cf84a2851b094c146429184a60a42147c253051d153e2cd854e88eb0fdc23a50cb84aa432a24ec59f0939126e2cf849a8943167c2504325879a0c92194c3cd06510cae1e6832a87030f2c1c0437b87960dea1bcc3cb06f109a612882688527094c14942e584aa0b92174c25505d1136e1fc84da88670fd421945138b3a144a191c3cd06450c9e1e6832685db095417642e784aa0b9a175c25505d50a561298294886b0fd421a443187ea10c2216c3f5085910be1fa842e87d30f241f451a58ce6433a2abc59b0aad154e2cd85528aa3166c2a845558b3615522d5c5990b55465e1fa9196a2db094c8b641e984aa07a2880c3cd2201468e2f186d0900f2404403481d903a07fa8d0c03d0805467e2e186d091472304451484d920221328cec05f0439466e43b88f6a3330acc0518290a32f019c3048434a32b038406e802e88070fac20151938b221ed42d15191999612ac65a518f8e6215e43b3518d844a0e248c5c18b037520664368818a30708cc8c15189847a060a8c3c73306f53cc6338866f0ba53c061e6814906453bee45d88ff920223fa77acefb1e0206cc0da8ef49e033c140d78efc9df73c0477d81b11e6146163c2878d0ec5460e2c887b50b4644b41ec518187ee19342e9517f808a198a1bec3cb06f945f6100820b030545ee8bc82350416078a303c6070c061e7a8bcc235030545de399837ca21f19041268299221d448e3dc9122a2eb1ef41f448cf80ee1fa646b88b50fd11a7e1fa84530bfa10c2157c0cf055d17d62fa869f062216d412e87e1119d45ce11b83b10b1a45ba1bfc3cb06fd45c61e5873306fd45be0cd81e4a2db19340558292a2d71e8c35f87528fdb1fb48b251698bb618528b3c67d0cf2174a8b2c24d01220a0a3e7c29b0f9d458e5bf80b518d11fb686f87eca2bf1e943a947dd87de190c3ee915ea2c300ec202515f849a026414144058bbe10123e7c5df0c820fac126809100761f3a43bc8b510ed457634a86930f3d456e43c880190be20028acc5c10b861cfa24fc59901b6127a8abc3c90f92091c1f451558f9216aa8a9c7bd0ed1454633483c7019e0ab28a7c90f122223a28a6c7a907ad10061f585df0801444e0489112a29744d43db879e908724244215149847a451e06d80fea28b40ac2ee902ca287046c26d4313878a0c4a8a0c7e510e144ae1e0912aa27f00dc200513d87ea0184072843485c300bc86a82e1064d44ee4308839923a20e289cc207043203fa89bc8b91023244440851358e5e1cb42e951338c8a1a02898c7310af21da2874c59f01ca43a2897c73509a6154a896c869117f230445f512b84660f6a894c04521c600ba893c72b03260d8a892c3cb0e76448e337879ea243166c1e5873d0f3d447e365876683d31ad408d82e883cf079c10081e8a21f16d48878660a23b17dc02a841a8fcb242c3f2511b8e661e7a88cc7b90ec5445e44f891d100544563a48660a22700cc07680b8a22321ec43743fd87d60ff2887c8db12122312886c10f005d442e1f58404a213190414d865ca20f032c0e181cd043944162008661220721cc46fc8f911bd20b60e880f701951f3e141882d0f9e21bc20251018dde0554193417582ea05b410e50ff8bc200f420250fd8d661cf417550fb844e07fc2d1881b123a22da3ffc8e50ffd43e60a086d921ef05a487ac70321e720244608904a1e3212448e88faa1df1cc42a94663813e032a32fc70b0e2e1e7a2d7c6630b5e197a876c09f05620a42875c137004a438c07d80caa1c70434085821c904f438c41350e98cfe127a873c59f0cfe128a3b6c2991fd91dae3b587830ed9436e032802e8013002400190da9057167c24f47e18fc220aa441c829116a220a442c909110921ee3e7887a800f001c00085f304b5439643d90e392122342870c6410c7e3fa286fc909105921f643e8886913b052c10e47d98fb2227286ec0090002234e2f884188fa71f4c469487d8fa621f286dc63f08c91f7623287dd105d222e442890911b51f763ee888aa1b31eac37f50d79212209a3fcc8ef0ff1053e0a78153005d43560a8814d005d434e0a38145005d4346398819d0aa5433e2cd8469093d07f60fe81f70e4e0d943aa90cd90a6247448643d987820f62865c10f05d1343e03d8081005d2f1e05a80f0977b2f1c687833f06662ef2687cbc71a1e0cc45eb4bc7867a0cbc19d8bc6a193080c10581e4a18f176437c86c0a18b081410681e4a1830c5c1aa50bf84a2170c16f8268a17b42f485f90c1204142f685e82fd05de3ffa861c78b0f06066c1be50c185e63fda85fd001217b404417b8ff4a17741ec346907ca1730cec19e8986a16f017c031821c87ff0fac1ff50b5a16a42dc0198f4ea16f3bfc85ac03500723bda859c23307ad) (ReplayFast.packedGroup 6 0x2da42528b5ca5b712cc2568da2a5b3066c8bb5291865e2cc21b3d15125220d9a96bc23b22dd4b5611791510f6620e443083daa40f4a840d3920706fd4666106919906fd4b4e6af8cc719f64aa639592a8a527062c395855d06ca4a4c0de52d1880e161c967c46908fd4b360a186dd03fe213c18952cb825604cc01752c9807e032a95ed2bd03420b92963c05104b94b160388168a57b07a495e82e6a587192c14952c1824a08840dd52bf8e4a1d52905d20b03814af63598552a577010404652b98b12065c09683b703c54ade19186e905d54ad60cb812d03c14ace16c9126a5630b641b152af821e0b9288fc5a3223e1d4a956c4db09f507f613e81fca5570fe41fb8550a55309f48a8929106c94a9e13e9150a54b066c0f150b38b12082c0a3814523ae487c85952a38dba0c4a950c471034a155294fc01f026d4a76234929c900b20140db529d8f061e1c94dc555253308344155297a40206f294ac56f23994a4e40b885aa523215441d520383161c9c90181bca51f201c406528d808a032a945c20d0aa94a263e988248fb71fcc43c4187850601443ed882e8247048c0c352878c2a4a163e98870a4d7031c93552838ab6464a940c23b246d491e1e59246a4ff0104882802ea4fb447c2d1527b873e499a93cc80710ca0f6a93bc64d105549d63028432a3b31cc48ec5273902206f2938c2470f92473a937c57f22dd46b63dd91aca40f0a44146864d240d49b645088baa4d7079c3b5926989f21222933c3d9037a499640b8868a4c7161c2445261832e06646875239831648e292fc197033200ba91cc3972471497609f8168a4b706740f25259863e0ba292bc19b22e1495613e88392485494e0cb812d03c549463c2878d0ed1493e3f988e2a49b1eec925c7330ed14926373879ea48f1cdc1be92458d5e1e7a921c66d0559490611c916ea47f1cec1bf456b8e6215ac3b451e9874647a291ec795058148ee0c592398e4e0d9291bc7c50b5522762ce889ca46b1f148e952338f5248b2918c55b230548be203847ea45b0f643aa922b91ea218a097c12f025200ba914c27d06c9489e8d2846901c6037c2a884d5005d489645085048b0b1eec2c252238e6248860ce91d8a43f032409a81e091bb1f4c46e521d8c6e2f1a8d7c7bb235d486e1098182a4330f5c8d48168a42f435419452158e7a155a0c3c1870375484e2668556a4231b740a18504a41f0524193520d8e6e067c1718380a417204c4038164a413229c4075207834e1552902c8111039480e3aa9201903224628ffc1930e560d928fec6c70ec547ee0c98546a3f30b7419151f7880e120a8fac149065147ce146916d018212128f8c4690aa147be33a8696a3db470c1ec51eb828205a28f4c7a907b1479e2fe849aa3cb06742aa51e38c1210ca8f0c19b076d477e10680fea3bb06342af91db8e4a151a8ecc4690aa9475e11a813103c1475623490e8a34f239c41c8853234e0ab20fec7270eaa07f448688390559474e11d85830b55474612291cf8af616aa8e6c4692397069c39e8554a3931ecc1ec51c7880e12228e2c6650559470e3fd8868a357167426690d08b0b16148d551c187b20a8c8dfc83510cd46f63da83d8a37744dc0de51b989de12228dbc0db234946d60c581bc91e321ac47851b38f9a21ba8d8c2450b5546be12291ad8afa16aa402c811100946ae11d85aaa353202443451a783ee0d928aac57f03c145363ec8874a27f23d446651238b461d5488fc8f5117144561ee83bea227031c0f05107918e22da882c05700b2087287dc12d005d20863ed8820a1db07fc46550eb8ce61282859c0c1005d2f1e3398696924f125421a49258f4e15842d1492382822442490c11b0d6a0baa48fc04521d52476022910685c30f3417049118b2243ea487c3eb220917d612585f49217177488a490984462f1a480c72f22451f7604c87dc855f0f1c15748f98b324552477c3c1229910161f5840491a70fac89f48c18536444a45ac3ed11a520b601f882c91571edc88f446584a643b21edc3c107b50ab61e382ac850709341414285849a0a12140c24d050110561f6841488370fb420d4315878a0c5212ec24b04b9096e125825a84b3092c12c436187de119216dc3c306c10aae1e382aa849f093c16d486d878242ca1ebc3c107ad0f561e083d487a70f041e944c987e2132220bc3ed082d10661f68418898f0fc426345478b26151a40dc86d103521ae436886a90bb21b442e485190da2142405c86d101507fe46081fe902f230440b488f9182223a42fc8c111551fee46087fa90132304404401190be00423f9c85f0fe51fae42f87ea8fb722d43ed48b3916a22ca3f8c8b50fe123b647788ec907f23bc41f483591de20d2423c901108d228648088a091eb244448748a9922222a242ac91110a9211648888449067244441948c7923a231a3efc91d0fbd229e48e88a6913f247444f4853923a214a424c91d1091239647288f491632394458419591f20652457c8f9115d225647c8894911323e444447ef91f21fba449c90b1125208e48488228f9b24243e64899921222623c0c9230f01246e4938780919b247c3c048cb924a1e02464c9210f01231e48d87808b6b232c2da48c5919216d2412c8c70b69208e46285b4904323342da41ff904607fa40fc82103fd206e41281fe901b207c0ff47df9036)) (q (ReplayFast.packedGroup 6 0x1c0c990c4110c1a117a98fc1a70e7a154a88fc7a7223d4c7606a80d7005d4c6e48491c3a3860f6a98cc24711f14c5e376832aa62b101c27d43158dba050c18a523b875609f491d53138ac206f2988c1410db2140a987c84d10ad4c3642a88cc974712ac5d15203872e480a985c4e10a2544a604f82532251102e20584b10956368a982c4b1094a3142981c4ab188d4c06113818d0aba46ee8dd85a2a527089c9494cc3867204fc36d8314982f305c661855d183d305e2ad8561182d4bce6d9855b1b814bc632b8756a5df055428952e98ab62e62973c22d02d14b4e36c86fea4ef04fc0a08c80a4b3065c0ef52258232045410e522384560e743d4833b07ad48761e5819b043915b62b685aaa37b066c1bf5191a32246f46de84af1b4546f625484b51bb146465c18b69094e2d728b9c19d08de1552886c5890192103c2444d5380e2497259fc4ad1af52c8e85f925892bb162490f92b5005d102e6de84a51bb10d9e3d886570e4a156c3aa42e38b0a4874205930525ca4c2491182e306ce354c25b8b7912ba2cfc1d98b23169d2cfe1718d53096e102c2c2921d260a4b94984836712ba2cfc9118b790b1a0e345918b4f047245d48a982c306861cb439792e716620b9c14790fb84fa4bc2591cb3f071a1ec411983d925de218459188530cfe43a4959916d1662358e12f82c092bb25744ad858d1ac5354e1b38585243a102c984858d260a2ae455b8d531ac71ccc1d8819b22ee1da43b586ab0f0e1284415841f08d646426a9c585243a102c1718b7f2612488c6f883671abe064c6a9838307664b4c6c8867f21d208bc8e4916d10c20b04429825f256634ba6a9c5851abe487420592e505c60d9c9848d530cfe43a48b682c305823644137826b04be0e1c697832f2175354e2c2921d08164c249118df11abe064c97282e316fe0e34969436785c6161490e840b2612488c972820501be038c07292e70cd2354c98084b7157237c46b193031abe0ecc8ba827d0e56064c1a1836705b234ba6b1c20d0b1a358a6a9c20d019a16344ad895d16f2354c59f8d63876244348bb4d5384fa1cac0c982ad107621541c6836485c7161490e840b2612488c2c692e5157e2b046fd8b831bea08c4171820d040a037c07180e519fe354c86281e3019243ea6a9c3b10766358c9778d9485c748742c2840b26122e0c2c692e5260a471c2c28dfb0462488c6fa8ac1157e163406080c91aa643a4983846b0842107c017819722e60ec48bb876b05c6464636785d2a2e74c1c20e8deb082219fc6b1829305860b046ca825f070e34cc8de81430dba48944324d538b0a37ec1188cff19de495c6b192ef1b2a08e41d9917522a60d0c39682e725e5102e205930d058a354a205c2c50816354e06392e899df0a4433b9276881708dc2c28cef15722adc6638dd5094e36e42c680c722e6022424482c51abe03fc2058cfb04fa033410680d501ae0b34017924303c23644088883b21de215497f8df099df4c342c2921d261208dc8c884b10956368c044858d018e45cc07f82c51aa6033486282cd19de09f41c18d7b0cd24c2c156530d8b0a487498482371bf6332c6ec84a51b7a1634063917301120b146b180ff19fe09f406690c5059a490c1c18d95261720e4119886123794c269848dfb170612b46ec5309a61212dc2578dd4a6132dfc2558b68a60f19fc07284a0a5cb4b946655305a60a2dfc5c184b116b94c1698284b7096a36e2982cdfb096636f2981c4b71b22357c6f8838703264b4a980cab7096e2afa886c205218a078c064910ca547050c95152ff870e09f48ff52fd818211b424052fb896e36e297cc63b04f14bde95790bca5e7332c67f8d631a6609f41c692f185b2415a974d2e9243a161411b82cd228e021c044922325e636546fd8ccb19fe358c9788df4a5e74bcc6c88cc719f6357c6f88c030f6609f41c3872b032608ac97ac36525da0f62979c4b11ae232ac6748d491b664bc611992ef84fa0e1c3958193237a0d94976c85510c54ba690e917307620b542c69240a5cf33ec25b8b22a5cb331c25b8b12a50f4a1c20151bfa37e0a82971c669070e09f41508831106a20e443382ad03de472290ec2d124394b8689d82aca4af0ec492b5255846646f290ec7b9058e0b3c970921d169e2c4c591823325c64b6c5b4863701a6163434b878f0ed20e0c1d891bd167e495443052e3a5c20b3c90e8b4f04660b1c5918b1312ba256c3dc86730d2e187c31591350b1a488c3b48b7907060ec48de8b3f10c209f4395819310a60d928fdc72b23f5487697084ad09660b3c16387b925ca4b9c90e92e325d21ccc1d892eb8b1a1da290ecd71243a35ea974cd49243a354a973cce9243a33ba972ccab243a32d2971c0cf25c212cc11887b9070e09f48de88611072214c15687790cca0d9434b81930c6e36cc96d92238aea488a970c585059e0b1c3dc8b7f1b22331c67d822f019e4b846dc863725c637542c686970f2a1e3c3b483830762357c13e9243107620e442a886107b20f4c3b7832d06760cbc16d8c031a5e0b5c90752e38f722f1a96fc27d070e0a8441888351072219c96f52e1819e08bc2c28cc7156e2ae43dc84a91baa19cc2c686972446187c3158df1226a1da41c183b11abe09f4395819306ca2164429883f10c24b7e156877307b14b7696d8b7f1baa12a46dc52dba5b6) (q (ReplayFast.packedGroup 6 0x3a549ff8e6309da3a4405d84f11cf102ee320829b0122175c1f5803b285e3a8c2718e8b22c21f3c437887910e60d5c44c87f311be4fec05d86611cce157c0845169a50a45a2a18c7490d8150be1f5890b22064582a16c4ed091150ae01281369bef37dc2ae8dfca8530b5413582c0a84f157465f5425821e04daa11c48d2815505622488d2a71b11249c64009887e0022705d41509da382aa10ccb5198e12b458950dd8be617c4725ce5f232e39fa71fc2330f6a0f6c89691929c17505474a8e4f21ba13a472585db007610ec201886f10f612349db940b1c1609b471f541f830214e2a0bc051282d437686e9414a83b204445c85a2a1bb3a542cf859d1c9a465c71f93ed1c1613a472590dd09d6396286ec5d900a200cc224840310f21fac86e5415a82a38f2a0dcc490aba36e29f6c59d0b3e4fb2a0cc41108bd505e076938e9d4f16742cf8ea7232e3b82088c59d0b360442a0ac4f1015a1202a09c4f31c79504608782eaa81f23fc464540d9b5212ac6d5540b80aa17dc20c4c4d8b36167c246853d189950264448360a80f08b43d685a31df61c0aa02c63f11361f64444887508ce000c20254038c7e14f4231490b8536242aa00c5c909b54ffe2cd859f27fb02ac3268474a7f7043c9fcc6ab05d54fde00e80caa7eb0da41db53f38b3a166c8a153f186d20ed29f7c32b06a92e465c893ef17f215845ff53ef8aba157c602524381a6490a9f6c45527bd456e8ad8126a7d72d546d484ad1b354b86069866d25c12086082869b10414fa6395930d25654f9e3d983d4a7cb1e6c3c48696a7c708cc3da87250ab60e7499d93e1a4561d4a088c11109b5450e1fc9142a6db21e43f5886f10f64db29efc05d085d1d5e3d38756a6e31b640a087af06820f6c4328807114223fc0b4850508861c0a982c73d034e0dfa916c7a90e4a48b2981c5df26e1478e03391e2a5d34c149818c4097232e449748b92a2371ee488d53dd86920ca29edc3fd27b34a1430951df8402477a9ebc7c123614f5602a825aa7a70b1c14853d19e1e0be477f53cf86ae45929e6c5fd08614f2e17593c98b920a4a9e3c36922d94f163c7854ea7871e5434b53c187ba0eda9dfc36905254ef6398854ea77705fc0b9821ca77317cc028825a86c3024c1b053b78be2110c029841886c318fc1b0487d8be2110c43e536989964da445a51658c820a6c8b253b58e661d929d9c5f3258d4ec62f884430c294ebe225868d0c254eb637792eea7471ebc1eb934f9cca1bfa9a4c7df10c1499e11292668213042435184ca9ccb21ac4834e39823639949a793491c720bd4737534982364e8c9a78e6b1cca39bc17b93491d3d4eae47288e0a7531ebc37f890710d60f6a9d3c7af07b54d3e08d8e651cea4e8c7358e2b07960f249d3934f1c714e9e9d382f91d3d4e9e01e810307960f341e483b5274e06ac43c8801024e05649a353a7880a3a629d2c53d09954e8e73293a31c5638e41e583c905de4d3c73753a385e239923f0c7e110f1046e08d8e2aa73b01449c7411b82360f2c1e692af05ce1aac9ce83cb07920ed49cfc1dd09f54e7674f8e39060239ba9cdc86f272f435c12d53878c8219729b8d10b22061972485c64112154db622585f100a64dc243ec05310f939ee2f8868d1cf54d861e783c905a9437607680749cf710fc3094e5d8be2110c029868d1c3301d43f4861290fb123420c40019cba09b40008e191c1a00cc7154009891a002443e90dc80034e1c70c800126da39749b08e931cf638349cb84431cea4e6c9ce4e19a73e38649b68e5d26c24d747498e7b1cea39841368e0d087e014c9cd53a18be2184a9cfce2b1d324db47498e5d26c239ec9d08e61053619049cf53a1a6ba39729cfc5d70be210fc346861311ba19729ced35d1cc14e6e23c8e811d3218fc2468099116a4e0643e8360a67f20bc3f8934a9c334db474985db1cba4d841368e19080621c43e988790fd609ac73d8e0d1cd64cfc9bf86f902be4e0474f5399a5b636e29cbc0371c194e5668383391ae14e4e2e48294a7231c4c31d538f806e100c8a08074a71b00dc43c88710fd61f4c03b833922d14e2e19c834118f9386621d84491c314d761e583cd079e0a3c9ae828ca7132134406538784da39729c2c14125a64e0e8798164a70313cc71c537f80a601da9bec5c90da14dee0ac9342a6f3014c0af8076a6ef0b9c17285c3003e09a29bac09101714dce43b8402a6e322d403a84af0c254dbe32680ab05294db61378e5ca6d7190c1b053698fb222029b3c59701a607fa9b2cad1066e2b529b1c4e90b554d861e683cf26bf18240338268a6bb170400e8268882b17c420a535b8a0e4d6602e8432a6af0264321846682370f2c1e6811b0d6a0bb29aacd95067234329a9c3cb079e4d129a8cc9d066a321a9a7c1d707694d3635582e6a697024405d5349879a0f240bd93478e2a0d529a2c09f05194d0e3798354a68313bc38e533f887617c48b4533d8bfa10ca99dc39d11dd4ce61e18727118d4cde1c8839d1a6d4cd64248860a6674ccc99a8d9f095e2d6299ac4b709562d4a999cb5b1b4212b46db52458d664912998c7270ea94cbe3e291b0a65b1b1c3679166a6571b640a08504a653029404d8482a64f031c11b81e4a64b014401b807722820ffa86dc21d244a436a991c6d902821eb411681651006202444f89050a0a) (ReplayFast.packedGroup 6 0x4cc2ac1c8ff11ea55a635f9568ab030cf419f8b9eaaff137c289557d8af24792abdd3830dfd55e61b4828ea7d3164c9f45577804a007c073557582aa0caaab9c24723591d5e93e8756aae3050c28153e9878a4fa2ab6c4b72ad955be1a3871caadb12ac584556b9f36559482155698ea21ddc37f5567824a0592ab2c2f91ff5558e3c38795069e1c72ab0c4392051557e1a083351a65445e88b8168aabb15841d1912caab70504aab555984160caa3f2c13f29391f4603a87e50fa146d61c991b4900b0494402555788261b64282555591ea23f2402c221100a0592aa9d19708bd55461d28c3aaa9f129c6bb528fa51e0592aa6c40d0bd13b96115812507363b940b3554b822e0872aa3c0db2a8d552625384b1196143ce8798168aa8f0274050948129e21272847c74f0e96423aaa2c4cd0a71550e1cd912caa831eb4a9fc16921e61bfaa9ec8d121ae4f52a9dc155065154e62588b0eaa6f007c046553585b22c0aa99c3b10ed14f562fb93d4aa6312d42538b08a9df045ca7748a99152218aa97c58923ad4fde38d93f6aa5b063494b92be837f04940b0416b837e07ac0e0416782d607b40b3552b83ea06eaa94c589090d549e29c84dd0a2554961998b269a1f067c687552383ba0efaa90c7af2431547ea8f833f06662b42a8fcb3106622b8aa8ec5590911546ea8d833f06662f12a8dcd330662301aa8ccbd5067e3652a8bcc3b289e362290cc22b2431545617c8f88a9cb0274a72551383ba11faa88d475075a198aa87c0430119543602c8512aa1715d43b15509888e3c72a83c1a7070101e68a08078a1eb1b6c87a8d52aa0b17cc9dc9503904e184aa80c6bf1b794f469e88f1e99871ebc1158cc2a9ff35e42568d8ea9fb08aca7dc3d729f3399438154f789864c52a7ac6bf25a506560ca87d4a9e7069c0ce83bca9e301942868432a9df0dac17554ed8f6a4c02a75c807109a23fca4e816505f21bfaa6ac78f0f0e5352a74c7a30d7e1bfaa73c6db027e43b29fbc7150bd1321e00993f698fb31f4643832f1939538e80194e31e2153960e380caa9a30114a6854c3824a304299ac015298540ce78f843d2065330e661933507ad538e21e9004973b0cdc5ce54e1806a3c52a6fc36f0525537643583d698fb0ccc19e8c7ca9b7104c28254d982ca07d40db54d7a1c604da896d193225a21b23f4c7e900e953562be8762a9a71afc84951078e56441aa68c1d7026e0094065520b824a088490554cf84be0ca2a66c25f27b9532e36d870288af115c02e93cca99312b465954c7a282234aa62d40f0e053246a62839d070a3242a62cc890722327aa61c01d0119530608982e8a97f01449dc94bda87601d2a5dc05d0861001e2f984450c26234446b90d710ee001c20154b9888a1002a5bd3d9080552d647d86fea967029c14854b1832e047298dc22f26354b362ca92cca4d7163493542e18b9e0b82487c5df121d3cfe1178f3ea8631774a1853af8bae4eba591c06316454bc63d292f0a627089c9894d538452354a903c73d240d42ce10190b292fb089c4be546d8aba51b2a57c0f92591517e2ed945ea2370f2c88d4e7b8bae39ea9b3c3c726cd487e2c4921e85030a6c140548982a25222977c6ef25dd4f760a493dc8adb08ec2b651738aee45ca8f4c22523d147662ba91d8a44315dc910516187d6458247cc24311f121b63da886ca1a3166c86854ad887e111481154ab84aa094ca54c3b7294f0efca52c19b0701528e2ed9414850302443208280a94311b406f849ca93f17e42fd879ea93715cca4d549d8db60c4aa4dc4cd29312d8e5b18daf16ae12b46ce533396ca4ccaa4cc19d0aa52d8e5b184b3095237325b1cb75094a2d8aa4bc2ff1e3d525623a847e89af1cd426b549380ca10baa47c20b0406078226bc19d09ae15dc2a94b65a91e2d9425484b51ba52d96a478b65094e2df2a48c64508e9523e25984b1094a2d9aa46c6010861522e030821ca9130994194513b9aee12a46b650a99a3e12a468b449181a619b42484f3f87a644ec1574f3b846e035c10e4f37a1523cdc79f843f1e753cde79b90a9888e42a279bcf3f1e6d521e220902ea90b17cc12d50a9889611048544f3f888a10e479f5483a48a0baaa40c59f01b60872a3fc22b02c94bbe27092ee92fb15742d1497b92f625f42e948af844a08bc1158aca913722bc44d547d99f6033c5bf430585b20c12a3dc6770ba551e62b4846928ef4a742d58201040a15543c7882aa4f7089c3da927aa8eb027c14954738f0e1e3c3b15471846e031c8a3546f84720fa2a36c18d28cd51ae5b084ab16e151a611381baa8cf089c0de5465866e0cd460154638f5a4b4aa30c2f91ccd517e21d91a0a74b04149d2545d89563282a2dc26d1cbd51661c181dea8af1aac368545583ae45faa25d44b09de39e2a29d2d328a3227c47d544ba8963a72a27c7ad2601513674881b31ce5512e725843b0bb613cc71e803d080621c43e98e7aa8930da41de5447804a005c0655379806a4de2725c59d0b3e392aa22c3b10ecd510e0eb928ca8831b2c1df543f90e650f646f865a9d4b16742cf8ebb232e3a92a1dd0d70fc550e60288615104e096a86ec59d0b3e4372a1bc09f052150d62ce859f27bd50ce1d980caa85f0cec942c1651dcb46a41eb4e0b9dca14f47754df79bee31ba084c4ad196d02ee71e8e9d1c16)))) (q (q (ReplayFast.packedGroup 6 0x3d6eb5a829d05323d6ab5ad69f1ec15ace346901cad6312ac53c548d80ba5232b57c439088a426ab56c55d1ad55aae0b496a9a3520f4ab53c601092652eab50d6a1201d5a961229146ad471b6c37e569bad3659fa692c13f02823492b50cfe105363d7aa2ecca928ba329aa5ec03329795a7e14d829d1fc55a7677b829b1e190d661ac8ffaad3723c4b395633abc62f829b8c22b26e14dae04c936a905f58cc417569980a252f2b4bc091036202dab4ad0d323115a4e2f09042ad2301440298fd4ad1f11f43b1568b8bbe176c820568987125a227decfbd088e3c1a84bd0971e66111479650978896111c84b4bc1866e2f0215ec2bd2be944ce249913280f3234c01b8078accf177c8a2562fad1658bc619560dacce58329a8d351173d5a3613e905ead175a2c1cf838919155a2e608838718595a260c59266ad0f0894b235685867234225ced351173a2eaaabfd57f0a715a0e222843f2101573e19c95cead03216441f9242ac3708ac1a0967eac1b586cb0656578f5e595c1ed566184fa490aa32d4652cc20d045e14b8f845608945c75469831a1574a34567f8f660f6ab3ecd190956344ab3dcd2d066a3002b3cc27d055559de1288278aa9f553cb3b84b1095635a2b3bcd6f094a35e2aa7cd8f2a9e35b2b3ac8ed0d2159ce3d98690ace31ecc34888f1239159be05f80c521a9571e6ce84ab1b6145de8c395c722ed59b6101821301fd59ae6a28daf25fe3392b34c60f0d21599eb0d822b044a2e4ab32c4d10a711516392818d0abe1512b31c78f033e552c1c0558dab1a1d52b30d4651a5d4a262058dfb1baa129c6dc4d3598160cd469a49f393e64a2242ec3c30db60ccc16c891b10a22174a4ed49d03ea0d8ab2fc6bf2cae488ab2ec6bf27c5596e2c08488acb312b46b456579cca1c02b2ace6529d1594e02a825ca1e7050487992d2aca30cfcae156318f5e58c2b27c3a92401070609281c0ac9b1afc3d1822f067a4cecb25ce6525a55646ac894e8abdf08ac1108aec9a771c9469d4c378ab630da8cec79d0f3657bc8ce8268ac930cfc5e75525aa4a2d3c19f8ad4aa4b0cec19e8ae2a5234a44a928b4ea5230cf494856478db60cdca7d5365807e0232598cb3126ca0d0419c8b2696632d3c5718335166159162138068a9b3088409294d8ac8756a46df563d844a58f2b20c1f52bfd58fe2528b6aa27744ec5a5563d873653eab1dc42100d158e6320890eac6f153c0d451fd8f1e1e1c8fe563583ca13b40ef56338fe202e2b18c7a31b25578eb1895e317bd58c625884a717d158be1c78d36a4fb158493e554b8f3a1e6c089954aa6cf4d9c4344d0f8346343aaa0c22d2a8158b63d783d6a20f0f0c883562b8c0210d2b14cf9d05f23ff2af5d5eb2ad5589e35582e8ac4b036c24e56238f5a1ebc6c754fb8f5e53ea6c5cc3d2602362a06bc0d700d1588636c934eaabf2f1419b8bd4a6ab557c9aa54fd8f5e53f2af7c0632bdd587e19f95a8ac3b35bc6de834117c1349e36c86db1a4d586e119961a9987363c6618d2cac37089c1168b8cac331794ad255ab8f6256aab0bc55d1be95856300842cac27008400e801304ca4354034506d85ea41b2b08d07f1f620be4835560f987e15746c642e1a9120b8285cd0b914c20cfc4b94a1d8f5e0f5c43288ff29961c0c36c8a1cac1b2f4c1108c38a50b0504942560ba5460b6469e5609867a346ab03c7af0f6636f20e0c39b2ba249940e056058db23492b01c6cf28e558062ef938eabff08941cd95d124ca06daaf7c79d0f1e1e6c3c395eeabfb027404d821cabf7011c06555f9822e0dac17255f780c210c2afac647052157ce16c92a2abe3029c10e54dda9ba2292af7c60704d157b62b7854eabd71ae438055e9824a08843d186bf2b9d569e09c832aa20f1644883897ca4031c942af818d2401507635f87ad2b4d24462ae818d12214c4e2b0941d2625579e323828eabcb228c43453838db205049c18702abc712ac5ed55e186720d0468655df88b611faacfc5732b3d53ae09f86db29d557762ac84faabb7095419555d9939627242e955d789662c22aeac0210861574e87894caaba308941cd83d6aa870cf4aa146818b861724340552b824a0e6c11083d710ca21a440388172a5548060dd920122d5573e09f86db2af557362c69472981b0e6c1c28c0cab971b4485e55c98986228498854b386f652cc1be55c783460a42ae2c78f0f0e56faae1c7a7024a1584ad555c19176168aadfc5870ec556f6add832aa69f0d0491186bf269d56a63d182272b5156ee1058380ab73134c234854eab6f011409b55b5818e56ce2c481e6ab63094412a8324ab5f191ca1b55ad8f1e1e1c2c38766ab530ea4ad455ab8442168c45d88b9100e2044a95d52b02c956a62b086bf2b4f564c2d155a58bf218eaa3dc67b28f5568e19d9284ab430ea4607559f89a6526247cc57b11f14e2e0a194daa50b08ac092839b25094d469c59350ab3b09541fc86b50ba5566e4b289670ba5278e4f089e30ba5275e4ea89d70ba5566619b94ca8e0b1b740a1878f0f2a228442685032546130c16b86b68e031c143b88700ab2f039c10e5595844e2bb2584cb09094a2c1aac9c8bb117223fc47a86ff2b231ddc8b5558f81460a42ac6d2010375562e0a09218a27f44fc95f558990aa2072ac3c72705b556162c48488a83301aca0c527da4fa) (q (ReplayFast.packedGroup 6 0x12fe23785970b26164423584578a2a373220ac4151d423a6c22b8e76882b13a44408e8f1d361a3475085970b2210542258e36882b3a842ec8e9b0d1a1d2444d84150b2e164471d88ad116222cc44988e111ee12fc32d80e90b66431c70e844d0086017404684df03023afa440c4151d423a6c22b868d0bb23814769889b0e923b3c4458ecd1102112c73e8e1691033a8472a8e9a882b3a8474d84570d1a165c2c888811d063b2c20a972709713a0e4408e9b0d1a3a842cb859109be3b6444884b8910322047508e9b08ae10fc7658edd11365c92440cea11d36115c440843f1d0522067508e9b08ae2204741c4e91d95220674d8ea108ae105444087d909ba13a474144578bb2111422b4e7d80ba11542c9858f0b2a1644283935b27be170c23484951bba136c9128529002e39f276cc87b11321054a028ed8ae4f225443f572184fa32e29adc45526b5222e31f97211116196ab92c4df1db1387626f8e1c910f224c443570d8f7e1a5a8a6c4952bed03de20680f69dc71154761c04102f20232741d4051d9d03de07b8e769cab165c2c8868d1c6f12e444b88b11c75115e22b8e369c1f11fc2348e0e9c6f165c2c8868d097138b62c985950b22369c2928ddc9c1f165c2ca85911b3614946e240f79d4203dc71b8ec31caa383c438889310de22142cb85911d365c8425d80ed1c5a11ec7414ec38baa234c7074e5590ea22c474d8e3b1d1d15262a48ee311a621bc44297211de538de13b85e89c0f21bc1fe44c788064534a024457ae1a0ff207bc5bf0b7a17542db85930b1e165421b84571cee111c22284391c42381c76f94bb29e201749ac85071dd21a6c26387d910ea3b0cb9380db221643fc018803b1caa38dc07b97249d8705e40c08e5505fe3b0ab93c08d0062442aa02c69b0b261654263489b8b26165434d8e3b1136131a71dc5930b2238ea22bc4571ced05d6050802e81ef0274afe817501ee4d928b0c09f005d115e21b84470872115c74d4e7d848a023222bce0f08ae39f271dc7490ac5115e2db845726b2141c744805d0b7e16f42ea85930b1e165434d84c70fb2501443a910b21fe45840188e3b1c5a38e47418179014212540469725805e03dc871538d81da4e32b91c09b014220aab90c5970b2618fc23144158b2e165420a571f8f8a2f1ab8ec89511a9119e31f8466a71b00cc03a52c78be60144437938d21ae4b1ab8dd5e726de20aa361c6c30d9251eab8cc3cd0dca1e7ab89c0672e255c5e371871cae2b1f1433985ab040a128285bd0b704d15c4e3048430ae2332b435f8caaa5870dc4961570f9f220be47fc46b1a48a0b9a356c6b10d5a1e7a866d0cd0ea55c3644a8872ae171a9c352879eac9708bc3d7964b07b506f611183ab016a06f2adcc7352b714da63998380a3530e841ec46a1825a04d48ca453f8f6a08cc1ed886511fe1b6438181412352183c1a086d90f6a08cc2c883c109561a2471f83db10ca218440388a1118e51fc99593110d4214fc082805326d146a61a091a8ae132194450932b095a4e8487288b4ae0f1b8436f85d29aa708bc19a92791aa55c1636c8702ae07084c250570190ca44aa8d4d2e7235244aab7fc2d52dfb039433f96ed21d14b1611492c4adf746a4b3f462d8ee20f6a310c6210c5a44d2b7cc7b70ec55bde20e9306adeb0d0489556f39e9e0be47ae5515aa2a3f7a772c33b1dc95bc6302879eadcf527c31d5337a66e5b9ab77c25105815bb68b682c0a5eb09ac97a523da47a0caab75c061085d5ba611783d8adcf35cc1c28d4aa1e343c495156e58292060ab71c22f2cad5b8613b827503054be612885c70b7e4be28f6c22f23da03c2b6fc3f707e611fab6ed6cb09355b6e73283d4abab171caea56d9adae324c1ce8cacadaf0e641d38d72adab04c40f149cb9392272c01756d38e4e07aab68c29920395b3e378879ead9b10b4b65c43300c220aaa7cd4f907b54f8611183ab016a54b230dc39d0f524f8491142ab8e620aac5bc96cb1692253c4a887830f1a186c1a794c58d961c72754c58b0ed50aae39896cb16920b3c15546298f1e1e0c34b461d8c3a18a489a42ab8e625b2c5a496cd16ee0aac56e87ab163a19a43998b3907861c7c75496cf16da1b640a088c71192531440188b711f6228430786ff26222d5c35c84c32da214945ba56d1845a5af40b28559023e4c52b67c7310a2a2dd4258851716ad53163d594c49d5316442ca8b750a2a2db2155c34d0e6208fc3d58b1d0cd21ccc59c872f0e3e1e348ba838307662c341478af504fa062c1b28ea910b2217441f8b2b0556095c8fa56cd8e625b2c5a487330e5a1e34196833f15ba08fc1998b2b241e47d40a4941125eb09b40c1462784d60caa30dc62f0c4644d20f7c6270c3644d20f5c38704fa1ecc33481eb055a07bc0fb92f483d720ec41c885510c20d940f591c8ad971cc41e8894f12a21e3c3c182d50d2e5b2630f862b2269512ea258e94ad8f1ec43d38d96ad8b30e46c9855f1b0d5b0e6f78dfd0abe319ab41d683210610e48434b2382262c8ab18c7ad2c6157be11495eeac471eacb1147e586721f92acfc7352b3d55f6398957caa771bbca9d51738e7245ca96cc3b125b1436e1fa90daa44f4aac913550d80ba5432b60cdb71b62157462356bfa23a4222b5ec7ad0b455aee32d96b9a2060ff2b5bcf5b203d5ad67b1829b1fc9) (ReplayFast.packedGroup 6 0x21ac6bf859303e61644476933b1b0d23b620b85930b221f1c6f7865719791dfe6f08e27120623b46bf84170efe164c0f987750b223884b348dee9c431ee43e38df31c42361a713c0f70d721df43ba86fe9c43241c435933a9aff378420b877f0b2607cc2ca87c50f9214546bf8ddf1b9614946d3860f2d35372e07b86b90efa07cc3ba868d1b95378620b8e210b2616542c88ddd0f823782710c515082e03dc2c985910e1e37c25f8cc45024a2f7a2abc49b0aae20aa269c4d30941105e71080f71c4e38cc2128e2d17e216442c98417153e1dd42c7877d092638dc20e8daf15421ae40f981fb09de146c28c8bf91be211ac2e985e3110201ac19f953e9c6f1b1c362851b2e1637cc6f88bf907924d3c6c34e338b2616445f884171c4e03dc35c877d03e607ec3ba92ef1a5238cc36285170a3637c46d78bf9066613bc6a6953e9c672fc471384170b2616447198e2d153e2a8407b947b0942084c23585d30dd64c2a719c0f70b2616442f385e311c23812716c0f709de11fa20bce2708d2133420b4e279c4e2fc42ca85910b26377407b846909c2105a713cbf10b2a16442c9856f1bb92fc65f88e2189d603da5f8c5150b56090498c91b101ee1ae43be859303e607ec3ba859528f22db46bf8bf11c5a149c0388de1068254fa354c5930b2a35fc1a08bf08d4f1a9c35494989c3b069c39e837c9c2f0d4411f83e89c1f246443583d883830cec0e04d4d888e110476548819a9a220476a4dcb87b6399437e4d4d888a112c70b4b61867254fa54ac67b084a1282470c8e1088a10fc76548b3834200ba2abc20d092a155a456c237228d222e19c90f48d7b107c33d84a08a93126c24e879509a7084c28944c78e62155a25fc49b093a1e3c94544178a9e15443c79298882b069c90a40f7898e105c2cb85950b2212fc20a80f71b8a375c2668571277903de20a84bf098e16542c880f71bd24b4445640f78a36146407b8417098e145c20a84bf0b225514269882b093608341fa8551111615c455d44d3882a131caa284170f1e57b220ac4c7082e10542cb85930b2a16446ee8dcd0a2e146c28c8daf17f237c42a4882b0ce637bc25a8e1d16ea0b346c344bf898e3a842c98591097e134c28c86bf1be115262c885930b2e373406d8b75096a01c44598dee89a7131c25f8ea10b2e164426985190d7e3752269c417097e134c415849b041a141c2b7855089a7105c25f878f099a57b225fc4c7082e105407b8ea10b2e164c2ca8591152e37746e28a95115a14ac6f386bd0a921e3ca3d84d3097e155c106849c8a9316542c884c7115a10dc2cb8dc50b26377420b849b089a152470748ad8b2a164426384170b2e37148748cf10b26377420a80f7115a20ac24d80df01c610cc2e085fd0ade472c6ab82952e423ab2456c5950b222a542cb8dc50b26377454b878f28f6134caf644c78a4e14942634549886e1054750845308aa12fc76a85491c41131e2bd8515098e105ca3b841723964c6428a84150efa165c0f985951b3637246a68d750a522f9c1a094fb115a0e2c0388dcb235e2d8244dc6932b49222e24d882b0a0e109410685570dcf1cd439c85d28b6719cc41544178b2e1654373888b08d2105420b889b0b6637242c88dc5263235d4750877d03e6389c6e5852917ce0d04a7d874b1de116ce2ca85910b2e371429893d71b362d8425a85b31b8d226e2ca85910b2e222c23486e71b8a105c20a8ea10a4e16542cb85911b8a4c646ba877d03e637242948e2717ce372c1a0874d29f51b9e28a86e7111611a42cb85910a323752373c88b082e10543738eef082a133444d8ee88dcf145c07b83f7111611bc2c8859708d2145454486e70de6105c750858f0d7e375c39884cd21de082c10785130bfa18ecae287b90f3d389e3dd87310ec5222e20b84c70a2a105c2c98591098e222c702c5171b5d222e20b841511163bbc263889b1dd2141c26f88e19dbe10e476a489b882a3a8444d8ef29117165c2c985911b9a222c20b84c701ee3a8428b8daf1c0a16442c98df107ee238435f8df29c3b1df40f9877506821c0c732967e9c0b37bcad2863b096a17f45ba8c5781b61282470c5910b262a7c3dc96c90ec5222e20b8519098d16ce31a8eee898f10542c985950b22377498c8d7f098e377c99787c516da16ac1208bf10b66149c6f045b3868238b403888ac898f16542c985911bba4c646bf85971b8610543be81f3098e37847168529096a2fc45b68341235e53ec4568de300d60e8ca388c56898f164c2c885951bba14c49eb8da7096a2db220bc5930b2a164420b84c70af63772263c5970b2a16442b484691b8912fe21b844d08aa114c7108ed51dd200dc2f084c6882f222c20a85970b2a164423b847b1daa38cc25f843708a611747658e1701da014c25d9727082d12fe23b888b08f6105476a856f097e0fdc07b85970b2616447028515153e37346f78daf096a2dd406d88e1047a14642d94e05911611dc23d856f0a2a105476a8e330b261644168827716ea03b470b48e191c21474ad2863b0bfa1282470c5930b2237bc6d784b516ea09dc8a348b3915a0b3c1a08d86915b1df40f981fb0eea43da445c4dd09da3a842f0847b1d1250143ec887521fe442c01d8e2688af165c2c9859108ad22062238e208b6718ecad286e70bfa16ca373c5fb0dce174a2d9d7032a4d))) (q (ReplayFast.packedGroup 6 0x519cb9483f907ee28d420a8a550b26232445092ab14b2555c2928a4a8fbb519c1fc83f7146a105452a818d124629843d19729059227c41e3866d0b26246c9558a59213e206c3ee8a51028214a44b947dd87ea0fe49d6851f142a04fc4b9478187f20fdc51a841514aa157c0c69467124629843d19729059227c41e3866d0b26232c42f91db0f0220fc463880f07ea293c84e8a5d2c4a250c0de87dd22a1519e1fb83f90e4e5c82955c66d124629843d19729059227c41e383f707f2164411385610b4622dc45f88cb26725c82336c2c913e20fd41fb86650cda126c5274923a13e149c52c87a71246295428c8a51059227c41e38911028214bc4b9509f859227c41fa83f7019e034c165894292471464528852714b215843d382c913e20f1c1fa83f707f210542b78a350a9e4aac0c5878f041a128c52780d30a5e248c4b9509d87ea0fdcb8142cbac4a293a164d73d2e4a5ce41648a6528ce5cac1658a5d2e36293c1fa83f7138e0eec32b909d091a427aa33d72b2e7a5c94b9c82c914ca0b2c52e87a52e36293c333859713360fcc1fb83f9082a29540c687250abe271c32b92bf122e243440b8483015a519ca968a5903e2088446389732e5214d4530572bae4a5ce4b9e82c914ca266c1d589c685970b2cb9249a5934a5cac4dc5651958a277c55a8ac1130626c41d59650ae7f022422f573d87e60fdcb9dc58708fd5ce6b9283f307ee54a60639528ae6f15ccb775735827e0f1490292c09d5b2ad455e8aa10f4a3ab2b99c3f507f204fc0a08a97944e4eb454b53318cae4cc2b98d72d01955cbe49896ef12a15cb611c83b322e95c961619724ae572af42ae8aac934b26942af8561154126964d6855b13495ca61fa83f90db61b6450a93ad14a15c961639724ae4f032c240572592865c6c52784af14b95c6e33f971aae4328d4392841514a95c6e1fa83f701ca128ab87c20b0406078ab84c3f507ee19cc251476da0361db481e57038ce6126ab77c19d2555439e07290e6ad734bb489356b5a7f2248408b90eead3708d490e5693ad263e7c17b8f8aad270bd41808ffeacd3223c248562b8c0a1bbc9ac55f1868a3c02a62c7b7298957b630286e326b15236339948cab8b5c3c81652e7827e0ce49735597abfa565aa64cb11299233129bec5b926f955d62ba90ee9a1b34341989574ab075a2c81585d7205155d61978bd499ab0cc466a53b58f7a4ed2686cbc506763432aa3c3fd0be64f62a4ec03b08054586129805d07ea00fc8b0547783ae56daa02c4352713170423a45afad7216ba9a8cf9b05ea3fea99fc5db000d4c2e2ed85f3296d4bae2ef83fc827b04ec09e87cca54312b45f551178282445c99552998ce658aa94bc0db0b654a2e2c383bea4f31634244514fa29e1a42924c6ef2ae9485622491692945459699f91649efb08fcb724e8fa1263a3c7be51bb85b24acc98792a2a1ef1824135910104d143d6055864d05213bce2e185bb0c753bc643d93b69ddf04fc9c487e49dd3157ca964edf8ce6109c2504e178f86385a76ec7bd07664baa76cc28d01be5c6a76ac2d920d53b4e2ce92489d9f4914176435f83160d7a26ac1550dde097c19541a1834213542a84ecd86d60bb224fc2450142127c3ce867b2a8d3b2e9aa8c069d7f1ea40c6855f24cd0d8e3bb83629d5b195c9f04ea18e66454a74dc5db08924e3a747c29b20c11dfe1c8877e9d130a3405195f09d0715fc98c4e7d84e639de136953a9ccb08ac93c4e558c4618bc2e947db8076100c3ed80b69c77171c2df863a9c6f0a747af4b9d973a4d42719c5db2d2538b62e085b90c75389e12996ee9c431b941934e0fa4be077a702d6b5205537862f98612973b0f445ce4ddd81f24d926e5c22b045e2b7a6e1c4b310ca23fc4508807068212dc3d6932b02825c14a3192e70bb2014cb844d4d8c8219825f3c24d01221f325b0c4af196123be3d4833d11de2194ac188628eaf1e9c3ab4ad195a20b6456948818d36132a3bfc33305b21b6c393877f11f653a23bfc84910a652723bec561044e447a3bac7510ef21a4222bc3dd0ec9105e36686c50ba507ee1e7867d0f3d07ce11391ba81ef16542c98597082e03dc22b8dc281ef1dfc2b493190efe105c07b86b90efa165c0f981fb0eea165428a85250a5213bc2938d9b1b9235d45f383412a7e01ac6a6888111db17f421648b38aea4a823bfc4170b2e16442ca8dc50a2e1dfa0d2c1a5116505d601f81748eff23b43bf85950b22165c20b8dc501ee1ae43be81f303f61dd46cf97131b96141c28584eb0a3614645f48dd516c22204035953f065a0ce4a9d8d1e96c3165c2c985911b9a2a2c544858f0bfa1b9c31d8553041e4572476c591082e165c2ca8dc50a36164420b859711da367c2ca8dc501ee1ae43be81f303f61dd45f48ddd1baa13bc9778d4d16c2347a6eec591082e165c2ca85191b8923b62c884170b2e23b26e5c4ef01ed35fe7078750920713342a8477f882e1dfc2cb859111db165428b8dc491c34a5c3a9477f81ee178c2f385b7082e165c2c88d9f11c252ec44046a998ce12d457b44178d52105c07b84eb25391aa620b8de10efe23b43e485150a521aa2476c5910b2637843bf85951bba146c19f8bf88eff164c2ca85911afe37747028d7f1bc2105c2c985910efe23b46f987bd0f72361c6e58dee91db1dfc6f08e27120e) (q (ReplayFast.packedGroup 6 0xfe41fb841522ae269449883e90486173c2de85cb0b8a19b44a8813f122225541678ead13ad244616987c307d2090c1fc83f7082a0d5c4d889e7155a244416787b11589279e52a82cf096e2a924d8c96114aa1c8a4a8c951144d26b6372832892a30b4c5188a2314aa14640a08a1e928712cc4da493185a61f0c1f482431262455c4a1461b865a0b2c16987c31542186c16982cd1262149c4a1c9b11359186e1fc83f7082a0fd416482cb065a27c416987c315422aa49d68a93003600a40ac802d026e0e0c1108125059a032c4a8818d0c36250c50689e712c20f1c06780b513a71f7c40781b692a325444e980b51e9d186e11082d3031a157c960880f102222e4560861b0a4e5cca30dc2d30a4e186a560c7a70b452ae6067920503792aa61c18aa90662088433682d31462288c4f5855f0a32164c0c68a1f2582050440782cd0fbe033c49d4aa986622652550c3ad28dd27c616982cb0f860b2401485cb0e660ebc1f4820105220dfa49fc23f0f7a0ebc1f44825806e27c2391c3f707f2254420a893e8e431c8c390882495371b6c19b86fe952f1e343b3488b8f56222a548c22b2cfd291e1f983f52e7d280e50c80711275270e1f983f50c6e117a1ebc58b07620f5a4dcc34d2e5926d64a384ad096e29a484e8a7c931712942588a8e930f162c27d497b8f7646c24b6c7ad12f9186e4d68a0312aa063406887de8a83161c27d42d3ae7a0b4a1ebc7b924950c260468f3685a70b4c4f382d315920c244c5833f1286173c2de86d107e60fe42a082cb0f5e25b4115839913720f5ca178869023e22fc27d85590afe464c55e45418b7a0b4c564830913160cfc2e786d1005a008c01485cb07e617141fc83d105920a4430d834314620ba4134898709f615644bd85411f1204944dc857f157a1eb4b5e94eb1175150601485cb07a20b241488a0d12860fdc1fc827d148e10545568593131e26e40928540930f00a42e583d105920a44506801b005a04dcb9b8aad130e09f4523898f875a29724c3c3f707f23fac7f484ed0a7a3fb22a0c3c707ee0fe47ca8f871f2e1504153928e92f708b41108abd0afe26e230dc2d312f6186c55e497b80360b4c564830913160cfc01182cd12c21494543808d00e23c42184c2d30611186e1678ac5096e4c4a184c5290a5a2af45488a8685a72a5c16982cb0f5242e44e185bd0b9e1b441848987244621944348807117e25b44da861b2e6e2ae49418aa892db00b41f9801b07f206aca9581372bb9186e1f983f923b613ec28a811f15360504a3f43098f520c2430d96db29d1186e2e785bd0b9617141fa83f90db21b6c4bd93ad12d90c2635f87a907e60fe4911934f10ca1ddc423861b0ab213ec08f830885a7270c54b85cf0b7a1b4401685cb07e6171400d83f9154204dc27d82d312ce278c4c7961f044204944eb92010ace274a169caa10052006c4e185cb07a20b241488ac1298e032c1ee82d329a6407aa63c3dd2d6d2b061f985cf0b7a1b441fc801b152e00b4550813709f615644e183f72dbe0ef420a82cf29a62b044c386bf20892b062e785bd0da2531c56054d387e6173c2de86d107f2006c54b802d026e13ec32b857b2ca1531e19f94d29583531c4da8aa9158208840928725031a195cac64e8f8d7e3a3ab6fc2cf22ae2a5c55089c32ca2555632b901e95431624b6f49c3873a0b2c01485cb05920a441c185cf005a0ea41d38391131e270c0cd91bd06f21e0c174834328dd2a5e54b83a9074e55544c74a97aaaa0fdc54b802900360fcc04380cb09052a5eaaa8a970596006c01483f307ee14b4550834d2dde13b41669726addf0b2c16480230b8a3df4b29c26904f155562e785bd0da204c41f983f928cd2a862de85c5059e18ea54bc3d10b9e16f43688529005a0fdc1fc8a97082a5cdc17583b9217a15bc1f983f902f613ea54bc5cf0b7a1b441f983f9152e15644d2813109f52a5e8c18ab915422a5c19e86bf0ea65554a7455578742460c2ac855b0ac229b4b77899ea4cb021c8c44a9187ea0fdc25284b324ca2a42a96c4b5156954a616782ca952f0fd41fc86d90db62a5aa63c7a50f462b02549c5950b262a4a445c60f1115293e1e083c7149d4996b12896081a303440679264a3170e5c8c549b1896e0b3c4d854678b1213ea4a1c3f507f2050409f8942a6af258484e84ad15214c4e1668960a58f12dc4a383f507ee12acb128a68a5570e8c75f4a0387820f1c1648a02a4cb2a2cb8d8a02a3b715fc4da509f9022218c92a4a9d87464b0493292228ea71c943d4875294cb02d49334a618dca0c9252ec19b06f1296687e854e94ab1e9c4884a518f4e4c4a527c2c913f1292e96394a2946b075c0654a1589ee121a4f8d4c700ed271e29e935693370cc44b9c5f72ca5250e51893ad1539248e23f84830b1a032a40dd1830fbb15642b0855b2e5d1e0616682ca8cdb0f141e389ea8b2f0fd41fb962485970b2cb9e8a64898f0fdc1fc84c685970b2c52e866d14b2165c4cd83f307ee427452784ad2a52250a0fec39503f90b2e3368a590f020fd41fb84ab05951e0625b89428cdb165c4cd85832dbd165ea3382c913e20f1c4918a612e521e8c33692ab14b21e042cb88cd10aa48ec4e345978b26165c52a9479149d1e069558a590fba08844b987810a3e29423c0c7dd03da1e044918a610f4619b416489f1078e) (ReplayFast.packedGroup 6 0x1df44f6818b035600ac00c8969026e251c196834713d204fc16c83630625248e3be89ed126a24ec4b482211246047c4dd894b2316205c48b8943059e28124a5c5610a4e2802491c1ab0efa27b44a383dd1245251e12a825114c227a419882d9024a3eaa49dc9350e8224ea4a1c7a5266124ee70b877d03560ef249ac6bf14111df612a8253131e26442e885bf0efa461c1bc837b141608043c183a907d2248c81086d1126a0d440928968926b0954129898f0efa461c1bc8201041a08441bd878307d224ec505892313220ea449a493b879200641a694d6926b17442df8fb9069e1b42491c991075200ac00c86bf14120d444b48137103304947c7477d84aa094c4c7899105a627fc0c68383075e282c2af877d12d208849608125240220645048527124628023bec77d126314a4500477d875e282c3be86bf0a5e28223bec3af14160954129898f13220b4c4ff872507061df2496c4b113e9248e16989ff0aba089c4618ac085a7069c169491188d24a6a417d18314010a06112838907b221844298869102e062c07491af14161c9c91c891124ce48cc8c6829b0502024401c882e922315649eb8a090a521454292896913fa4dc44fa46798cf20b0240dc23b22a91f7613e8669234e1a423c0c2dd07011dc63d694ca8cdb0ecc8a9461b83261cac1b282a1106a21622e7c37d06f2172e32594368b7b5c14a28932a8b2f1c1c387879e8a3b184c1fe84c78b6250fa1fccdbb188a157c6d743f7ac5647d21f9c03d07e50fd6370860a87e7456c2014309844e08941118b4a85a70954129873d07010b2e112822312810b262b0875481a305543779526805b22bc1e9402984565beca3f402384fa0b6482a401b85a6149c00d802900460b4a00dc02900360b4c29592c680530b4c293801b096212d42e58954804714ac53a401b85a6006c31a802901a20fcc1fa968304e63cda00dc02d00520b4c1f983f507ee006c03580711e6e256438d96250b2e2a3c20985191531006e0168309145604fc4ef81590052186c06882d30046006c1fa83f70b7a0234166962505962a3c115881b073219b455a9219100614743b8889f27162a62016c2d30a5e00a44c182c912fe129484e89788053186c49a861b14fa1e044fc8029019a034cb848a688053186c1648a750b2200a401680230036272c1848a190b9e0ba409f822d0fba2a1c263899f25b20fe41c68a38898f293c0688125251e06140c684c714d90fe630d83091432293c2e7802d05d20fe496c90d1147229b40c9958925651f7630d82c914ea00a401680230036272c53e95572a511e0630d82c714f919b6068925c8b7b034416983f307ea3cdc38d878086130b4c1a583088b2f03441f983f5088e4202184c597126216f4168830905a61b94488866d0a4e2552336c0d105a638fc3ee86cb12c10c26169863507e60fd4184894305a618d41fa80d107e6270cb41866c86130b4c011801b061116f62cb893105a60fd41fc93ad01a2008c00d8983153208ac0a085bd00d624ec49645bd87e60fd41fb82c9156a16f4547962512b2248c4a1c45f128516f62de84ad12b116f616984a50b7a29f249dc2d3011229f440d8527156924b604681690a62201cb808ab48b2f165c16982cb1262034416682cf1306256478880710a5629f2491c93107ea034416983f30c6a18e44c1895914fa01c43c0cf2508723c9a2cbc2d3059624c4011801b059a0c26295808c81a31e0418480d10b2e248c2e58ab492471e0440dc3f507ee58944c5459781a20c243c0859712ce25622cbc781096654b2068c0d105a224ec18489230b2e4d5c55e45978612251c1d08597103625522cbc3090f0212cc84e84a915150c263c0843705a6008c1f9801b07ea165c496863512a20c22496c59705a614d44a383d101a224b44c184af132a25e22cbc78101a2165c4a8897905a2129c4c149238592248c4bb8781134a25644aa909d094a252a4d2c2d10b2e25dc3c08ab5094a2a3a491c0e9124525de3c084b512ed2656b8d82d4924700a41f9801b07ee248a4bbc7810592172c4b3c4b112a9254629a82d2928f24c4a9480d113061e0416582cd096a24b249dc2d30a5e259a3c0c781127616f4169493b81a224d64bb89318a5e0b4a3c0c0d10c3625dc16989b50a6a29d2068c0d106761e02488c7bf0c6a1c722e5c3f507ee129c258962515150a56246903481a3186c06882952e360b1c2e58959094e252a2e5d71b095212d45474295ae36251c53482c7095e29f2068c0d1128e0b244a18a7481a30a5419682d3122209bc53085cf01a2172a488c3f507e6008c00d815906111c8eb4e8f1c8cdb149c53a45cb805a0baa14ac32d01a219b41658331004600a42e58295003605640468a11140624ec4f58723132a032c4df827d016a3be2391d72d14620b3c4df8a2b04fa195c790466d8046006c0ac808d05a60fcc1fa83351276286425a8f370c6a28aa30dc52b05a5034619d80d08b7b18e452342c98a4e0b4a121c587115503461fc83f7082a0d5c19682d305920b2c3e189f11542186c8ab83e9134a087c12189310cda16f406889610e46255456082cf117224d44ac88f507560d9a068d157019e034416784b7140d19b616987c307d2090c1018aa100520fcc00d83f70dca26b4137871d0196171627584868b7b0cb416482cb13e20b4c3e18aa10c36))))) (q (q (q (ReplayFast.packedGroup 6 0x174412a85bf004e094c00c90bd0da21f0c70b946f07d208041bc80cb07225adc800833112c926061a6834f0b7e174436882550056094c00c89812d2604dc4c78390930326441a6834f0b7e1744368898104aa094c4ca898f13761dfc35f89c10cae429a4ddc00704aa094c52182d920ae26d613e89e0932b00ac00c813720421afc4d98819130926061678957000e033c12a8253059e260455f82290efe2904169898f06f22a8c4d781850b26157c1d49734932326944af8a2f13220d344ca82cf158526464c889b18ba209542df95ca934b09541288343133f0c94191878504060fa24cac989045226445638007019e267c522899513c9267e3d580070cd20f1c12a825305a60dec1bc8aab0e3e06142c994e6932b26244c88ac7000e09f48a8883d109a0b643f2499184aa00ac128825300320d3c3e18e1728de0fa45308989136e04dc1008a2f024a0de419883911f61262e8a792be930708e492d497f847e45d24bcc97913820e944cb4979871a0e3c4c6439192f20e441d389c092f327941c68a4492ab3e741788ffc81b3101c2434007800e0364162895512f212b4163895692f30a041638a8c81b3036400382c715620b144aa497786b60c3c18890ec92d34da41da49678f721a5a4aac0d9000e0a044aa89319262254a4aac0d9000e0a0449dc4b7095e2a2249bc933096e27521c4c941127a0e244974931895625223beca5b0f6a2b0c52089db04a60eec4d796b70ac21df2478d67311e24f9a496c25504a65292494c38b138117d624284e90905036600385f501b2389c3c391d0908b21144d78ac31d7e2a8a422c7b3108a26dc555818d24cd211632b898d1d7e2742417c22f2cfd1a1e4e28a63072a28ca2fac0070a4a17d232ac56908e917d614085f50caa299c4a284af14f119563198949094e255a319c4a9096a2a322fac25104a619d43e282c1040a473a140c0e50cfe389a0ddc72b032608a43d594e6800f001c0dd8281140246bc16a8007050228048d789370b0217d44fa80210b8e12a428a89fb08665c52140c5f513ea0a044c88845037627bc8c1855d096212cc25289ff140a24dc8db89fa8beb17d442281bb13de149450091830ab2471a140c007127618cc502892d140a17d40dd82d5011222b41404633800e16342fa9235140218cc25982d1126d001e32a89ff05a606ec1db80068cab195450589bb0b7e171c343855b140248d42938525140a28244fa863b0cae183c8204687941606ec4f788450d0e19544dd922d0cae281491a882e92471624242465583762644505800707760b4c4ff89bb037627bc42287a9031a157c53289370d0e48b432b89228beb1a1c00381bb125217d432a82d3077517d600c80271252032c42281bb13de46bc500909f0032009c49480cb235e28044c880ad000e21140dd85f4925324a4498893b8b0a2802498c0c7126e24a425689fb126212dc5024931926e1ee433986970c6e24ea494c0c7126e001c0ee86870caa24a450084ad13f611a491087830f1e24c434b84bf08fe113c49dc4b313e924c60dd82d4925348d4a3c8a05095e27ea343c1bb13de08ac119893112d1195650589ff037627bc05688451376195432b8a050d0e3afc4c8468793fe06ec4f78845246a48c45004655837627bc3d480ad108a3ba44c880c7245a156c500923505a917d6a3689ff05a60ed2140c4ab13f5001e42281bb04a2407c7e882810bea0b5449b8683246a280425989f50c6e40742eb8007080e404a2fac281108a094c4dd80c72d6d0a0612988451fc6407c32082551fee09447e88e7113765adc05681bb13de0f0449480270b9a00644c880cb01f23c4c0288281141645dc8d789ed14020d6c3da893b24aa281443086550d0e17d4463493b908a094c4dd96b70032009c16880ca850321140dd89ef0f523afc4ff82d313da5a2414085611401248e1688a04908b26ec0dd839913dd1df605696888c67471c4fa43518c662f1a182c55f0ea506ee4b3893b13d20d444b4895514120ce449181bb0efa27b416c877f0fca282c42583b3108a2644092830492cf24ec4f489230efa27b44b0c25512b30b647fb4955927627a41a8896906620d3c49d89e90efa27b44a8c255062524ee1a1835112d20954128924913fa00ac00c8a61064a0c8c50486d30f2a084c49d8a0b2e5a264409b894b824a251e19f8f8c9277282449181bb0efa27b439387a3059e281449d8935137524ee1a889690b2a1df44f683c31226243445088c72656199c20884a113f50d4612a825106a257c44f449358f4a195c3a84351926a0d443be89ed05b209540138253003226ec16782cd140a3f7c7fe86570536282cb988f5c926b1df44f6825514120d341b141bb8376248e3be89ed071a26ea0ddc1bb14161afc504834f0376282c35f8a090efa27b412a825114c227a416c89bb059e281432b8ffc837706ec4c886b90f7a0eccb96918f13fe1df44f6834f069a0d0c504896913d20b64959930f0fc906ee4918969037628240d5802b00320cfc09281371f1a0f747c74923837628243be89ed04aa09441a68f0113d20d8e199831385b23fd20ddc25503760be409282ff1fea0d444b441bb9246282c3be89ed035600ac00c8527140206ec2ac855d13fe1cc4455852f12d204dc1ee89468377149c50082270efa27b40c581bb0a5e203c4298813109a) (q (ReplayFast.packedGroup 6 0x1c0678253016a3d6c96f477d800e033c1e3825504a21f7c0ff886110825ba41e987730f5e0cb41568a61136a290a2b5c7bb0ad515d607485748eab297c4e18a128aeb095412981bd230e28cc00380270032032c4e281eb84fa07aa1c8cf0112e10d6e2c39250854f0a9c154c25504a606f48c38978854f15d44ea8591131a089c12a8253037a461c4e0818b0722001c1e382511fa23fdc15482a706b6276c3d88977137a2694422435b84aa094c0de918713823fdc1ad800704a23f4415382a90efa26f43aa8591000e0f1c12a82510f6a4954434886103fe26ec463477d800e0a9c1548591078e1df2422c25504a249244e78591000e0f1c2e885bf0b9a171c4e2925510d207fc09c814106460d24acd477d92ee1ed43aac2cf138915d61c8825504a606f48c3800704fa28fc3aa825504a606f48c3800704fa265c0138019136202b4065857524aa0b34519457584aa094c0de918710d2205ca368a3d0e6215d43b487b9253a29042558a3a8eab095412981bd230e001c13e8997004e00641cf8297053228cc16680cb1ed51a1e00382a505a9151e3b384f909010e4612a8253037a461c4bc830e83d70954129839320ae3dc405a8941134a0b6449c41bd9252094c3438019004e07ac0de82c981965ada0dec1eb037a15641648687131224a41c880070a8e4cbc9eb875504fa28cc4cb8a411486089433486572ce214943078a368eab24a40f582c90d0e26241c8825320c6195c52089af14b648e497691e88a8f07ac0de82c9131224a4003875504fa0b442a34755932e158451f454783d60b24343898912520e4412990630cae1df4558437994ae25042568a4c83d7001c49481eb04fa1a1c187c2531fc507ae494800707220b240de85590d0e0a9412996b7018e24f416a9235147e265425684b3147628dc20392ce837b0b24343898912520e440de81eb14660c3c32b8a41246a460c51f430f87220b240f58a33037a1a1c4c490a10b0615dc51f8a3d046648b20f5c2530d0e001c4f48928837b06f4343856f203506f61c8892913121a1c16481bd000e26644d189970e4a09f497f819303d6216c42c8853135e217c41f88610a8e490c4b08461252e26820dec2c90d0e24a40038253037a27a451e41bd85921a1c4c489290722001c392818d061e28cc13e923b10b62164429881710be20fc48681bd0a8e250c4a0846114b64a5c9218a4c861f063434389891252094c3d482250eaa499a164c687131224a412a825305a60de44c0819b061e0b245108993044a157c75f8755ad3e48b2164c2c904aa094c1bd878306f2066c16989890eaa15648d889eb0ac2272a3aac25504a60de40cd89b7015a0b2418789890f5206141bd871f05a61a1c933875505a221123aac7a924661d54119822b123226a44b1886b0a6a0f5419b89b2859324a418789890f520954129837904020dec3c1871f03360b4c34380270032032c4b08f5b10c623d43aa85590b560b244f5c9a30ab626a2164c7550592272e2af8a9e861f09541298379030a066c4c082d30d0e26244948391000e0f1c01382510032294c50989990b26157c4e5894101960b2c05a8ab91ede0c3c7b949cb872209541298379033626644c482d314a6157c2c9898114260dec38f868704a23f44343898912520e4412989cb20c6195c4f3c2d114b5272e1c880070d0e262449483c704aa0aa41688a5b0f4a195c3aa906f139624324dbc687125226c612996b68d0f2624494839104aa094c1d083ab0d0e29744cc498992520e4412a825314c626241c3839f148a29744db49899252001c129898913d229124c4c2531fc626c4196839114c6001c12a825306f2066c4db822507a6218443482d31556164c4c08a2f030a0dec38f89e712be0f1c4c48353158e1ebc36d88c70cd20b4456149898722298c4db8225000e0f1c01582510032262409b813f024a07fc1538fa0936324a4003839114c6095412989eb04fa291416983791302066c5558185145e26dc2c98225065e26c443483d293d70e44531825504a2094c824905720b20c3451789c31e022b1c1a0898893cf001c494839104a6298c4f38a45070e27a613e8fe293cf0e44531822f000e033c0748929078e0954013825104a6006416983791302066c5558185145e032c4db8593073e02d47b78f73061a0c3c9a483d293cb157c96049df941e270c52149b1800e0f1c12a825104a60cbc835904b20b20c3c15381fe92c31ea4b7491e9125d24a61c889c513ca24a44ef898d12c247a443188f504aa094485e89b10d72298418289bd13a2279c16989c092c347a443188f50ba209542df85cd0b8e094c4b089c105a60dec1bc89d10e3e06142af8a9d22d6566c29789e293bf0e444f28929138a277c4e089e912c31ea412a825112c226f492489c30692273c4f0962112c927a64ef89c10722279449489c504aa09444d889e714c226f24f3c32f1da9277e12a825314b924a64e2825504a624a41d18379033626324e5c311118d270e12a825106962982494c929138926fe0ce857323ad26ee36995a6932b29142ad8a3c932308d4b6a498b8f4a262a4c7c03b2695260612a825104a60dec1bc878d2ab10e46166800704aa094c4d2899107220b3c5148981131e283c4de8657072a09f4831498193220e444d28993004e094c00c80cb137a0eacb5b43919302) (ReplayFast.packedGroup 6 0x1c49782cb12660eec1698961129e21842af92ab127648b22bec9491262255c01385cd0f7215f44a984a5128a161c203848908fe11d416989b5127a1b2c4ad87ad129a0de41198cc3126525360dd8027003250ca2bec1bb070615f429491ad263224ac29285270a2a087c4a0894512b625343d7955b06825372661c1bb0706001c13e92e107b124c64988cc31292129c2928944998712d4257852514cd29369388a4c959318549bd8076958f09f4b40923a927720e414d9242926324ec49844d98e6a1364a4c4aa98aee06745544ac580ca522a561c55f27c12af63d286bf067a1d4491593e6956b28440f04aad846e031c2c48aab949e0782554c23722252a9611a917d03bd2a8e81082f91fed2a7e3de83b322612a76071802e9533161c3b54a938ae606744c844cb820a132a547c5c70bfe17f4034802e95174c7c23d8414950f1c942ad88c7116e2b0253ec7950f0e1c7230cc0bf01fd185e30c85ad0c2d29d630096f094db220c9ea4a6984de0b02531c3a722d529762c4819d125211a4064848094ab0cf4b2a933a8037006c72a44178036105a0bac01b02e91b9e00d86e6834b006c0d24a518036383a350c01b0d41293e00d925e948f006cb644621803618820f7c01b03dd28f600d97069473006c90b46c380361b0a30ec01b0c3928de00d96949467006cb374a318036343a517c01b24c128ae00d9612944f006ca3d4a2580364cb2511c01b263904be00d812e9443006c965495d8036257250fc01b2251286e00d91669433006c8594a11803649fa507c01b1e61283600d914a9417006c89a4a0980364352503c01b21a5053e00d814e805f006c01745d38036174a502d6f31ed9280e48593ab28610e4612a82510722284a500c46905510d463df835093ff521c78d49fd888a52724fdc3eb293a00ec8d949f9a1de0ee24faca672d6229c24f5c1bb141e28a41d789ea93e3289449c84ad143527be7ac829b1f9527b62ae927a93d7195c51749e984565aaa4eac2532d4127462c491c6939f00ec1ff4963844e258a4e5c22714a126ee11783da860b0e8c18249b780ce43da4dac7312a1524663d7891885c3174417049b1a95606ea3c0c19f0f0126be0718ede9353045c76649a5868a3df24d1c2331b9526863da96c6932f15bcadc4995813e4b0a4c4c01b054a001c8ca4981abc2330a4bcc7a32ad125de3d1959292c71e9c93e4943866653aa494c56f244d24661a09284838308ac0e0488b868253f242ec33d2c790b8637482e0908b10dcaeb477d866657a23b9c7a9269d180e19d952a8aeb0ea4ae14547868254821c4c3c525990c3e301919c854f038cb1d41eb8f5e56620dec5df0cb506ee0038773037609f4153830e837706ec1c481eb126606f425689cc837b06ec0de87b9178e16fc2e685d10b8e07ac4998389096618dcaec41eb85a206ee3b982a703d606ec42285470efa21744e289bd0aea275492a886110a64c9c0ce92b313a121760f581bd0b0a001c3b9827d037607ac06381eb0efa431412982a704aa415c12890490a8e06ec11b80ff011209cc82c830d145228942588a168a8f06ec0f580c703d606ec11b81bd0a8e15e492d45478a8e06ec0f581bd04aa009c2e6825108ea1634a3890c904e60c8a2a3c25504a207ac0de858d2192079c19587850f1a151a422c2cd03771dcc15381eb037a001c12a82530d0e1ef4b969131108a26940dd90fb1451211642281eb037a1a1c3de91312e5a1dcc153800704aa094c4d281bb04fa415c42c82d9144121660c992a8908b06f40f586872e5a001c4ab8669069e21143d5895a908b1dcc0f581bd0f7a44c44a7872b0b265cb4153834f134a256c42e89388ee7001c1528773108a0b5412a8253037a461c4228a410ee624f40f5972d06860d3c1a68a0f148625bc4458a37096e149451f4845837a1ee40f5877304a609548c3858d0ed21e3c91a8841947e24f425989670c6e28da3b9c1eb018e0a9c12a8253037a461c3b942a783d606f493582a68fbf0b444ed477d837a162c0f542a981b620aa153c2a7070a0aa4153838d138915d60de858503d50e260f5923513a90a9e12a8253037a461c15482a714650aa616781eb04aa094c0de91870d0e1ef4154893d1482474c164c4b7147d0aa60f581bd0d0e5cb43de9131071a06ee00383c70ba216fc2e685c7069e0d341a1893313b627444f1959b137a033c334859303750a9e1cc89c083d70aa412a8253037a461c0f58997000e0c3c13e898c83d715d412a8253037a461c013801903d60a9c499838905910a9e15391af037907ae1e882cd0aea095412981bd230e001c0138019126624f406581ea8aeb0a9c00383c70ba209542df80270b9a171c00c80e9019e088c154857507a2455c3be818b01961f7c4d2834f069a26f44f1959b05b23ac477747df83d6001a3bec2a901d2095412981bd230e009c00c80cb138202d47b04575855203a412a8253037a461c0138019019615d43b9d6b7138115d6494857505520a9c422818d0b26001c11180cf04aa094c0de9187078e21643ef81ff0efa2184420885b137a5ba41e991270ee60c34157485984aa094442c89bd24922462494c2a71252250a42cc13f10b1250e0de825504a6461c2b58a3c925315d442282a7037a15ac4e8484581d2009c00c80cb108924664e7814110b314a44b248458446))) (q (ReplayFast.packedGroup 6 0x243447f88c70d121bea319c1d10cc516fe2038dba8afb037c0718a208723043ca3b42d3834e1cf4982837d21ea07a420a42cb855a1de491442c9899a10ca155c25504a20d2478040198032095412882ab065a0b3c16482cb05a60e4419e89851e0228b2169c30b0666275a165c2c9138614bc4b842c9867e0cc419d875485570064167801905a60b2c33982c9126627141178007019e0aac0dd838307a621a43fd886511fe03c434b85d10b7e17342e3860d0c6a09d431b89e3139201c40f5895085930b242be892d0f1a06ec1d8801905a60b2c33992350d2e006412a82510c1a18d413a8637064a18cc343893112be1afc4ad4633957618cc35f8ab68d0f12cc4988a7f0d7e2a0a2bec00700320b24165867303760edc2c2857d04fa21022bec019059619cc2be857984ea259a169c7c705a50aae1558019059619cc34b827704ea03b478842db8f4e156c89142ab8592006416782ab05a71e0c3dc89b0855725044b0894112660b2c00c867305b606ec1c183d310c2214c155895f13620edc38f82d31276253a155c007054a06ec1d8893d25fe253c15585790ec50b260dd8019059e0efc16d802b876a1ccc3dc95be80330b2416d81bb0d0e0f8c1ee8019154240441648255005624e41b1cf8d05f23fd2015c2c906c609544ea89bd0626270200cc1bb07ba009c00c80cb059200ac4ea89cd131a05644a6436386160b244958007054a06ec2e882550b7e173412885c704a60b544e183dd13c615f4192832304fa1e34105838113bd0b264958363059606ec1c180070ba209542df80270b9a09442e3825300320cb4164830b14c20c941918abf0f1a082c1c089df13c621644978aa72442032a164c92b0376009c00c82c906620cec50989bd12a6277c1d6896e92a70b2419889bd02b20b6c0dd800704aa094c13e892f12a6534417982ff1f490b2649582c913ca14bc003825504a625944ed896a93cb001c2e882550b7e17342e38253145a278c4edc2d904fa3f7a4b8c971065e25aa4ebca2d065e297a164c2c9139b24ac4f0852f12c90b26196892b06c6001c15281bb05aa0f8c4e68aa105912736013801912df032c49742c9948629044b78535059124be12a8253125e0bcc7ae89939fbe0a6c7fe492f85b6254c497895785364112497c2db04aa255c7ba492b86c606ec003825504a624bc196833d06660cfc1c883e312a2273435f82f305fe3f7c7c5827d1272275c4958f5d016a264a4e6c92f065a0ccc19f833d0722254416d800712a609f44eb8a2913d6276c13b89cd1e39276e199833f12d60cb412882792086022c3078a1693af09541288253064a3c04191878d2b7625ba4e6c92f05b60d8c12a80ed1ffe255e16d82f11f3e24e47b6495384a63fca4a8c25504a226f4780896492931f4c9d9830b159124de0a0942e925f24bc34389db24e224da49cc1bb004e006451a492f85b6001c15281bb05aa0f74808800703760a9416a83dd0afa09f41f1802700321afc49580cb13a924ae0dd8aa1076629122bec2531fc10d8e0dd8383000e0f1c12a825104a6255c334857d1292256c3d58363129e164c4958939064a0c8c369878d04160e0449e872b032624cc986922892570d8c4a789571292256c3d5857d000e19a416d81bb07060a94013825300320ccc36d93e9127a0b5449983ad075e032c747895e86c725244ad857d04aa0944169893d12563c041b18938925715f44a4895b05a624f4165825504a224ac4a8833f127224bc192878d2441254616c800704aa094c495833120aa09f449949498a5e14ac495857d1292270c49c802104a2006404682790e2e254c4a8893c92a7001c1528aa105a925461988950929315f44a4852f125f24bc01580191256253609b81251f1925264e18939066214bc4954945831a27923e0c7c123a515f60dd8007054a0de61ee82d485b70de42be85270a560b6a2bec37905961efc31a8bc686f31ae40dd85d104aa16fc12986d10ec21d643ae8379000e0a940dd8027003215f416d84070912032c1d982d485b70b6c53c8ab10966255a2bec2cb0ba2095401082510b8e19cc34b860d0c6e0b3c13a857d249218cc498c931128212cc524493183760e0c3da925510ca23fc4988a7f142e0cf4b514931846612cc4ad92912cad18ce4a98ab714ae08bc19e96568afb167c21984a10426086419196ce86f31d842c291ad263208044b442db85b6254c258894485b712d425b8a7085970b2c16d89310afa18cc16783788c67149431984a9149918ce9388a488afb2a3452d84ad24e22ac216dc2cb12620b6c546863314f212b42928ab085b715f491a82cb000e033c0dd838312920ec416d89cd151228ec259925504fa299c4308637107247144b342db8afa06ec1658949076248d4003822f070617442df85cd0b8e12b44eb8a3f04fa330c921876f0f5e20ec171885513860b6c16c89f0929348d41e889b10f061e3c4a684ad09522524538494d951212cc53389498c6e1a5a2bec0270032032c1e881bb077e0ed401385cd05a611d42c3848485970b2c49882cf12ad0b2e16589410afa257c4a4893112ae25344b0c2330456254c294892a929b24cc4a087a9198624f4169892d129e1c7c3c1878f127724ec2ac855b2502254a49dc9410f5206ec1c183d910c623d48b5895b0c6a1a5a165c9410afa257c4a481bb0706) (q (ReplayFast.packedGroup 6 0x85e009929e822302ec748820909da0442108c0bb09da3a42104c0bb09d63a42088cea305fe38f205dc20909e6044473680bb02b2166410482170b3a14e421b84f104223a5442090dd067e185446b887707fa39e2104c0bb02b208244af821a841313bc4b282111d2a38f405d90dd067e39e44a0844522d102ee1048211022239b473c84ef1d46256c71782ff0175082610482111d2a176c209803d1c22504c1c894351cfe10ec1fe919b0f110e461088e950bb610dc1c883fc8827084474a85db0412442c43a88e50e523844a1a8e7f08761e24209944a8f13044473682111d2a1e242cc87970b361c7475186f90d3a36cc6dc855b218d1ca621b82091c22516c209c1111cda082470882111d2a176c88588710fa621bc86b90dd0c2a4fb473f833312e50e460888e6d086e21c43e982111d2a176c86e8e3d0c2a1be44b542098422082471e8e95022213c42098eb90892528c01b932510f20e4475244138422082471e84f11d2a437420986f9242a39e2209c211041238f427884f31d2a3b5c22494a3006e4c9443c8ea707231fac9bf4217842204443c4879709e61c72104c21102221e243cb811f07220824209821709c21c72209c1111cda101c21b811f072208249f9806b04223a5420987eb10f20bc449e4413806a01dc9bc892a842f047c20942098412085c03581110306084410d8ec1127213bc7684391823e082410b806b0222060c26183910435104e104821700d604440c185990b3a14e21c8c1110422512c12b82788437084408885590f1216642ce87970e3a4c5429c421184ee086c27881110422104c1c88e228827104c088821b09de13c413b82110f221a6c3948599080e16741048217030614e43798951286223dc3f8896f12c2393c9ff84791c822304714496f88261a6c2cc821b080e1674104821709e2044413b81830a721bcc70d93ff08f2384c5018e0892c304440af8ebd27fe11e475588c11c611e4676389611cb11ca61088277043613c427781110e520e443a48ec702be39621c8ce5702be3b12108c21b09de1e243c885590ec6104c104821709e2044413b818309be101c2cc82110b36167c5c881e1018e11e44b783910e92382c5b1496f843613c41048599042e044413b8183080e167c5f78c05094a2f92209c209042e086c278811104ee060c26f84ef080e23cc2ac87910f1216742cf8edb1ca23b0470f815f12de1d8c5f78bf708262f924b7c21b09be13bc77687491dd5254610d84ef0f121e442ac876309e2101c47981110b3a166c2cf853d1ba236d46f184131d763b8417f8e4c8723086c23c84ef080e23cc2cc859b0b3e3b84773853d091a2d8c6e680c70ac2313210dce7904360e444b5869d0b3205e42ce845d0a721bcc4a8896f28623a724b7c5e111ee21dc21c83fc872325bc708896505e60bf42f0821b12a2014c21e803711a64e3c43c87eb26fe05647338e73072203b4717496f843625ae2798ea292cb0444736421b8222156410d84fb27e625947238e5905e6390a4b2d3f30222259476382f91d5d25969f982ff05e23ad24b0c15f1c49086e38984e111e62584137821a92c3085c2cc859d0412254eb70853892a323cc73f493b8662342a3cdc041026d1ca671287491c451316a008474822309ac2cc859d022213143948715283d1ca67088e5f098a04442cc859d09de1c5429c8e7902b21ca449d8e948e5339e472f8e110e5239fc21e93248e5316742cf88ec898b044438a82750f36131472f824b02220cb42ac82090422078c71e8e9521ba101c21b86b927ca560c3c887890ab21da42cc859d0b1e166c2cf8e031cf239cca268e9d07d60ff43a7869910de31ac62e8c5518ca31c463788230f62518c36c86670e52503a3cdc4f302211316203855908fe09d420384c504e6117a262c4070ab213140508488898b09d472f8e950222504c29690dd080e16742cd859f280a01341ee83550616097473c882910ee250210dc407086e1e6c10d85990b36167c72f8e3d1cf23a2c73f824b007a0fac08280550bee0ffc437887310f61f3446f911d2816508c0478e8508ea4ffc74e863d26fa0b0473185df10461d046a6827f098a196c2558cf4929f18942e949298b36167449491431d152206233800f110123ce2ce859f08a623b234ec69b0d3a253c74546998c7e190474293ff1cc5044613a8e5f12a2092c74a884121ba3a8c4ad8e7907d6258471e81110d32075c739874d1d3a443c73193ff1d0a18fc411886f11b623cc1fe865b0c1e1b0234cc95112b6258471e85590f221e2434c89531ce51a661c1896482231a6434d81111d1525960228ea302f62594a128e6692cb0bdc73949618ab2047c27d895fa7e624a24adcea31d2a15643cd87910f1216642cd859f080e1d8c34b8e9d26661d2434680c71bed254674a8559041208444a88e2f017606c408f81e1080e15643c887890b32166c4ad8c43188a156c3b18c4a92b709cc2258e1092a71d8c88a49518ab23a8c71780bb023e0be427d894fa7e6399a4a6cafd15ea156c57b49418bb600f4885493d9c2a528c759493b88924c9249cce951496512a49bcb8107662d2a499c22b126d24c611986d914a924be36c8772925b5624914492b80a2392a494ce3d28c23a8a420c5d91d451d5619f965e8df71b74ab84687833a24a42078a5c8b231e9c2c8915f1226) (ReplayFast.packedGroup 6 0x3b4639e95069d9f52b4ab0902e8a13142429c4eab9d562402766c19f043a044c1c04e63803a398a765c08f08693b1e092964e9d8b0dc41474ec188da20aa75fc6bf1b213af6116941c9d7735cc35f8d709d1735147458d16930b1f0c4c24eb9880e117a75ac49512bd3ace04784329d6308dc0f04eaf8a5614b41aa475f8eb61d7a756ce7f0a7d3aae3c6836d064d0dee1db82df06f50d8e1b190109d4f023c2174ea5aa2e3652751c11d005d24ee49d8bd29d3b1cdc2e94e959da61bac2e94e9197ca0cc468e4ac995923642284c50909f534466888d989d1f08c4a0e4077a87601da725cd0b1c963642745c77f1b711ca61168ad4899f1adc39484cf02ad1ab635684fa9d131cec2e9475f8ebe14fa0eac1d50b4e0922742d30727f939fe37686e90ba539e61528007079e0a1c1b78a07043939ce0d285549ce30a4c2e482ec8c93192429f47118e121c4429f4981980226046fd4e6da01a10ec8024e67ab8a4f44224956a9cc700940ab450f8a1e14e272fc53f07021fc43784e5986de0ed272bc36f043939564a883551ca31c3438c853e9c9f393c79784391e59393e22084472129393668383331ae1392e19c8bd29c8f111c8424e439e46111c8394a1380ca284a720c0a301cd38f6a9d85389c6313a42424e2f829e524a46ad43d11a938a67178e291e6538be7148441213538a621f844b1e5d389e51e871c9c4b02d46194e2382de05dc10e4e1f8a1a117a70dc09f0b9e0a3270cc09d01953446688833917b1385612b8001043a282448e4e138a32478a708d13b094a2d12707c20d040a078a705c78d0f061c72704ce091e2a112c8144e09888a380e2238f1a9a47380c6918c329c070e841cf8c4a8393074c0e4821c9bc7145c95645ad806e01442d64063813e018c9464a8b813e19348b68a8b08e93746623839f1add16b603a938f0fc616b49cb4063813e18440e680630f2137360ab821c9b9717c46874dc5807e4d949648d4d940e256a6a0d017091a4052691c3ab1ae53486286842e9a1f176ca5b4cc38bb64f64a4e4cb180a217cc70c4c6582e205f410e4c5d85fe408262aca4f04393136087802e988703ec079821c91c3063439288e09513101c5444bf79ed6175c7b447ed8fda4dd25f7c0c728812c2611b819b03c12bd6505876295930ccc6854ab1960a2c0419b8b12908b21145584a8d89622a3253aca75252212cc96d8a3f066e2312562c6e70a9d2afe9aa955f1d952aee6bd83351a452ad64d683290bf618ea546c4a51a4121164228a8d1941211642284a919612ac65848b0e95471e4c2aa4a8d895a329a544c52726652a0e1a08bda94eb44ec948832f2151299e6b484af1add2976897847494b71fc41744a4d894e12946fe4a4b894e313a522c64908e9290e59a8d41095a3512520d2c9090928fe59484ad1a252316b2c8b428b7f16fc440c8811bae12a45c04881896658fa2dfcb5f1b4a12b42df469b8d364e923ecc9212396450a2dac5dd0c7e0fbc29e869b118a16d444487d9110128ee7b2903105363f9a51acfed1ece0a6c81e4a2d8ac2156c6214a298346067c0174a1f8aa611d2509c51124e9284651180fe941b081490d4a03879a052410e49f18cd259e21bdd4a706f527ae11b879693cb2a8c7c749e3899a15bc98f49df86d224824edc9890581275e15890f493ab018c02f821c939b12ac56f49c981fa08724e2c375043927060e1821c92c301044b049bd8e660ebc3b349b1826a523a4c6c0a704392616372956e837f089419d81be92e30874527896092df056c0db408f811e2b124b5c08f14e925960478ab48b2f023c2cb46b1811e1ac24b0c08f29ad257e047959692b7023cb4d465f811e197a4a8c08f277525060478e88927b023c76741fb811e07ea49cc08f290524ae04796e69253023cafe46ad811e1ab248fc08f2e15247604790b69203023cb8c48f7811e3cea479c08f293d2396047915c9083023c88d47f1811e49123cfc08f21b51e5e047921c8f23023c50f4729811e4892360c08f14211a7604792468d33023c8824611811e2472303c08f1201167e04786068b3b023c506459b811e44922ccc08f21c5163e047891e8a7f023c3cf421d811e087227fc08f0386535a265c08f158a10c205cc00f000a02e2264c03501da5a5a209d0f523950fc6888942284e30d0429f42119bca129c6e2420983ba52ba088d0e5284502eea11848d281221fa047c0bb1d2213b410482110706044449486991d4638f404786f30e363a5442090dd020a380c34e843f0e5239e4a2f886f10ea21c444c88e50fa6132c26486c10c2213fc3d287250176163c344868d227d023e10489291c7a0414751869d0d320fc42cd859f0b3210dc209845d08b609c474a8e791cbe4374420803d28be092c02a886f0f9a208c43d808f0c7a508c23a8e8488271664088826b1cbe1a642fb824b1c7a384401a8437041224a4751869d07e21ca473c85e10806104c4374599841224a471e81051d461a64108811101763a442cc859d0a7213a40ac81811cf238442f0843d07e606ac2c391148f13161c1de4729817613a47484699841224a41f880bb1d223a8c34e8e7f1c9623cc9f68e951c22210434c886f294613a473c4699a1ba092c209c8230d323a72138c27102210e462c483be842308247518e730602084471e4111822239b210dc0250525)))) (q (q (ReplayFast.packedGroup 6 0x10ca6cbcd970ab636229a7cd731ada156c6b5534ba4fe04945255349aa9e0e6c5254f679ece120a986d30d17a54b2e9659331a6622e042578dd6a66312ac25b8b6aa13b3d6c84e532f86e20eda996c87b28154a6694c869682c35aa40b0531d86320dac10e4fbb8d1a40a24f2d69313c93e0e2bd84889ea73eec7c181b31ea53eee0da81af1f7545668ac896a9dd31e8c7745313883e11ac2e9530f895a3252986cad5095a2f42922c20b24894bfe8749196a5db33142528cb2a543273425b92a0a5bf07440e3821c9db71e5476d519f8b6e467a966c2eb0d0224e2965cb851bfa12b46ed51db8226476a963c6710c154afe8c0847ea55b1e643c5871ca55354547f9529f86d6072c1dc529ba396248294bd6270d56431608b8113218a0b9a942c7b70e394a0e5e88bd509562f4a324d54f067649fa322c6450c9149feb1995e317d612946004167824a059a3f6c6410fd949f620b8a7c8d931b242ce49cd95c2273456c52758c96191c3884ead879a3ab2935c37527260bb286ac03b21a9498636d813f2a81497e3ca878f0d6e289a888d1112815497687a84828cab19542444a4ba5d231145258c669a9f12dc2578d4ea4b7314457c84ad18cd492e51384a0a4871ebc92152479cfe28e2922c20303bd37de2d08df6998711146614063a6ba018a921c3412b1529460dd8a50981b0e6460652399f42258a76ac2151da938beaea8e2e95371ebc54d4a698cfe29a230cc0d50c3145de35991769e471eac7914925844e24928fcc14d23f126f63de89bca4670b4400c5231810a01fc0448019005d167e12b859e9573088c55c4eef878a3bba915c22b285d25de35f897694cb0e7c532516585364592913d15f193948969a290f50f2e074c23f46558caa120a616c2d1003230b2911c56f09113b1e1108ec6a43b062c960521b864e56c45044f739ee609441915217979e04946194ebf9d7e364a301cc690c06300a907d60d17a6364c61c8d871d8e3642902c5392cca4eb251cd5b11471480619d8be29c9b393419796089efb300c5e58f7d18092f261a083371791392ea328e4a927724ec19d832f17852efe197833b177d47f62fd85fd0a72053c28984d1151d476e08b821ca3af41cc21c90749f2f3e5c6b64c25984a312242ec85d1b71334667e8cd119f61dfc66c4e8b9d1636ea7efc1bb148e3f7a8e2c6cf141d3cee2e4864b1fce14fa616ca0f1e7530966168c4b0efe3092034c14f0a0e01a28dbcc93067a32aa7efc7b90ed213ac7ef51b3ab022eac19d8c9c996b0d0465a51a785c2174a8cecba7198e0d0464c4e959d2a14fa8cdcba1195632b43aa8c92a32b11e423d84fa983f46545d34963983e568464f4397872e258a8cacb9f175a55745c4518d845623be1ce88eea317552c1725189982232b4653955d192545de1b682e694bb29742e95169817a030c01751678a72138c9d649eb877e27ac1db515f983a0e8c667515d8f72259c8adc78f0ed13d0e21f8f42a2ab08dc06380fe983f0e741cd8c1ea29f1ebc1ea4a03940653bc780496992d20efa8a5d0db065144fe2209022a26b44b40f98c0ea26313ac244512fac0644ba2cfc0010b3d44be8fe8a0ea25357344b3512598324aac65e512392d63aca88dccad192630449558ca496132c241db51158d2e2f1ca484fed846e477c7f651138f521d449159222a21f176465843f987f228b4625855d1b69441612280fea1f706ec0f281e70082293a551c20f1545373601280a91b9943de1e68a09005e087408b832a9df359b48c448f7818e08dc89c966d23be03fc47b8ef8a1db031c871d1df1d61437609f89e89b9b1a646e650db946659b286ac03d1e9d434e8e88538a18f1bac30550c58796087285cc6cb2df142de3c5879d0d2d420e2f9950327653c96792844b088e420a859c44b214d42be3c293c29e4b3c942228f28a1533c3414c8f12a14f5b447f74fa59a46066c7d2509f89de117a84ed6b71ed60a5c7f8509b88963c5a845c43f08823c6a7a0d08b215e112c7a0508b887e11047a44f2f9e5e4c7a321d04f2112422c246c643091942567e582991fa142062ef87492d75123604c848d2702508a837c069034941ae27a8484a0c7192c14750579c723a6482ac29b1cc14126325853e910f12341b0c361110e12f27f6c4e903c13fae7b4829b1fdd34860478d21043927161e68155138a44027f4c14b0de13f9e2fd86f09f4b3e946b983951a6d3f7e3dc87649f4b0e841c38d4a904f209c4b94d1b9a362f8c5df8337179d3e861cc83a5074e30fa0abc6e302ad3e5e6dc8d172d0e311268dd395066a0d0468d4f7d8efe2f0a7bac22915ed3dce73f83269ee339fc9074f6f814e537a7b3c4890ad24ff266ac36905ce1724a3a4bb9866234ba356c91f0d592ebe5d7833f19a92ebe5d78bb88a1314247754f3b8c9e174a799c207042a060a798c0a705253cbe0f48ed08e071eac3814f238f5a1e8c6fe4a37818a02fc51b4bc5978a3024603877f179917862f0966720893a261c087371d113c862f1891f0da1217642e8c449df303544ae4df79bee15842ad8c609ddb1cdc39d801a9c8f391c7954eeb879614fc74ec59b1d393b9ea84902a9db71e3476d4ee1a10a3cac21e90889caf395c4a04edf98ca4cd261bc561186d2ebe1998bae9d8b192c7624edb8c9e39fa76bcc01024a319a76ac11314b5) (q (ReplayFast.packedGroup 6 0x86c49e4031806214bc1c84e4fa522390e259885c985b36e419e8d6c959331142568c40919f01442f988ce92c712cc4b14031806209e226bd17309ae174a53aca7505fe0bcc7d64a759f720bc4838498d836245924b1cc99198e0cdc64148ed94161d9242ecac9065e0cf4697469f9cfe47d2018c3910a5200c2239ca0722f110e6051898c806300c41c882d1003253f41c88637006210e434982d108e650b4168869e88e7060c8be8a0d1e66052ca1984a1108910e61c8803105a20064a7e82cf087212242418fab2516427221cc3910d2618dc01882cf0d2a0b4400c8c8708721a7c0c1917d2dca3b54315861f08e63a241da469fa51a02849004473adca283453a443980621a54349839105a24d4c8bf81832dca052c79d821f858e50da018c6950c3e1a4c31582d100320e4411a82cf043e0ed431b8031077e1ccc1638207040223b474487f10ba641dc61640318d2a187c349862b05a200641c88235059e087c1da8eeb0da60efc39982c7040e080431b860d11da3a243f885d3185a11ac23780311e422174b504031872208d4167821f077e0ed4399862b0c3e18343498637058e1a5416880191dd61b4c476820704023a243f88c2d0ba611bc23584730c7a1d04065869f006210e41c8815905a21a0c4b1885d8a1e2d8c19e885d28364e524b1cf1120064c940de904e91db0e4411a83bf21ea5cea10fc2d100321a4c34a82010c56187c10f8e43072208d431b82cf1fbe44fc4b18c91236e31f44768e4ea27f0b4400c86930d2a0804315861f043e390c1c88235040e081431b82cf213a321ca2389391e0229d69ff861f0d260b4428d8433094229d2721c69d281d23b6a9d91f511da39fa10fc2c70c3e18ac1c88235040a087c31b82cf0d2a1a4c30682d1003243d44158483190e4d1423f84311dd61b4c2758a99108a10e4b6b93990a1e0cf4a7d4439887244fc78a44398872111c78b4963a312258c72155038192030450354fd826228640c154eb82de539e494928ca9bf043c49c44159da243d420a54dd86d60c8aa6bc27d0c35534e34b866f0ce249f2a1ac7d31cf54f963a481bc87230e4413c515d8b0245721c8c63507213b9e1179646948f291c88c43918c3e18ac1c887c50af616ac103820304023e0c23f80a10a2a149491a82cf05a200643418c8727ca032c21980310d265c543568a5d286a18f42378323228613eca2b874129a654948cd8ee7037a3c5403894d7067a12a45f654d789522f42a69d003037a403a849c01f01ce476a5dfcbbf179e0cc4683508f89d6079a1c8c39104f138967128b42a11b423c849874d211935fe3d48d7ea99736945af84ad1b7551361bb944ca96f306457384ad182552b68548f1ca95750dca49d0f5090d50fe0a9943e872318d41c84ac184622b02900c4ed08fd466e8cd833d240151ee5d38bab1712513c5d241bd837a1012a1fc0e32c8929b6536940aa0df082c106906ea0934d4c8249474a33759246b850578c824c0a790ce05088e1c8a1c8c39129260b441678f208d3f53c434f95f7190e415c96f4f219c7a1422287c8c51ad914265988e4b0966346a1c8c2790a12143c167848924c60e42287c5090d2a1a4c30694931c6e0b1c167862b0c3e3f7c24190f523351426a4986930d2a18ac30f850f059e0b4429c84fd015a00643418e390a121d0452388e51d2a142c31e8f20a0ef11ac4224f219e22400c01b844707fe21bc43d943f20ed142616894d10032548c7908509076d143e30f862b059e1a54349860d2926143c9ff8fdf2337466c721896328f63242287c61f0c560b3c16386950d26524c1688019268a43d477585390a1e142c24d90f5268a4d4c23f84eb0b120924643895f06ea42f2a53d103080552965828b1306822b32a45d4a529162f4aa52c33f06763642a4fc73307693eae16390f485ef0bdc1808faaa92718dc13c548b867a300a69cc395074234e2a41c12d0386023c01744c78806131c687547b85a20064775878d237951de1118adea8cb08c41138aca837b440c0de54638abe37c29f2c205040613b49f28610a8c30494991545fa00a3f847e7848d200d4ffe80793ff200150fe2ef943f080141deb5f904e919f233c30950758d8e1b3c2e95059a0b241dc825848d20e9516e7fc82f320593c3e78f82f31e1d23b621988ed00c211ac4155451ad9623b2a26c64b0e7d507eb89941ea897476c17451ef8f8a47ba3e3c7c7178d50f685791f49427284c2514a1589f22852a1dd263077d3b161f18ec50a7d50d62e98fe70c8950ce2fe8eb285170a2c16054318cfe439c07296ec97472e9c5d18ba8a85f1a3430b54239cfe0ca2a0fd53b085a524c3028328a82719fc07282c0a81f48fc2e95409814229129ebcae327ae300a835d06b0905500629f896b0de13fce73f832492af3db44ab8ff2a7ff0a647f050918bb6177c84853f38cae302a71bce37201d4fb632b8dba9c6f38dc80053e5814211fa9f0c6570f4a2b0a9ecc56f12214f5e2568beca78711ac23f53bb880e498a2c7c0f30b1d4eae04f93a5856a57d29cbc55f16e94e561cc9182a72702d4a36538ba3b60baa9c0c7c328dd4dfe98f81e91c391f663ec90f526094dee513849aa6eb3d640d78f86a6bb59fc1ed96231bf54d569aa8d73075230ca9abd6710ef653ea2a5c4890906152c5225355873a0e6c6255159a2b2) (ReplayFast.packedGroup 6 0x288a1c4cd171f2e36a46db814312ed07b64bb860f03da07d469783891bcd3ad690392bc9b1b0a747b44d8b9fd6410269fc3bf197b0ed42c387332df130fe10e91db1a7d268e60b8cbc92ef268c6c88df118d233ec6ea93e7031a25da4d1d6230c1e36bc6228ce51ada367c0c695d112ef08949b3492fac2e31b23ecc807114247aca0c932a8ecb591cb0294fa8e53268c394461d934657f41148b4a8c07084c08e8a9c88af4a2c5bf41d5844251da016c63704e6117c1678eaf216e00b4276852d00320754087831909120114adb81cd1252520a0eac6370bd209cc22f82cf1d5e09ac31490af005a138c276851700321adc195820b02a2154c244847f26260284a02402d8032145c296802d0f72180c3b2876308ae07542c58eaf076a0f3431b90af0d2e2f1c139826b283619c4765845e88af1ee400c84570c071874314402d803218dc167827304d60b1c85790b71d5e117c01683bf076e506c2c489d1221a030427d847f03a228243cf808f1d6900b628b8637059e09cc163845f065a00b427d87d913c900b620885250a5614b428b85590ade1624b069239125e3a3c0568c8725321e844bb920f005a219443188a111fe23d4a6495910c0525de89685a31b1644b44bb8c3f289e363297bcfd12106429a747d1f7193f43d484e492fa5ee24bc64c8c9d1d1e327a3ecd1430fb22482b01d12106363872afec9a30e522f4aa96cb491696156c5a8526783f203c261bcc372c1d44d689a8c9924ce3062a7cd63129f104266648109162953fe2f584349aef156c6fa4b45968a53fc25b8d76a2cb459458254c99bfe37a49958c04925f38fc6638ba7197224bc66453b5965a48445b7472984621ca2935c019005e49ac0654a5baa5a296a97bd2f7161d4c3e0cb81e2a2cb4c3c64c507b961a2c3c2ad8b148ddb026c07341fb8dda07ea839c921262922be4578b8c97832f045e8459f8b3e09a2825c78522c93dde83d90731eee412c2f98cc29d47293c75151c3845e470c07852f7a25a2b545a78ebd16a10bf6805901b05fa40fa935ca4f02394906acd941121792aeea648aba89ff083c27f4ebd867e3af2900d2f72b3534fe053926a8d0f48cc3434c919a7e32428fec3ad2481431e33d90c6a3531684900428b8f5246a206ec0dd051529a61d793b48c8f039453442bf8c8e0afa626c2551899279e4f3801894f300641688a788fbf1f7c00c44cf8426133a72fc5c723f937161e58e5e8a3b176c28e4069802601a2543c0191b89164e2c98a8695730f1c55c4f3b8c8e3cea470c55f11c138561288e1489ff080427f4abd873a2af2afac4472c01444e1ce9112a1bb0cd486e4cbd999232f42af8c1884374e9410d55f18cfe518e92d8ec098c7518c6348c710ab6318aa12d59b284a42f2ab6d59b219642f2a64c3412d09496e210954a96c35324ab68b61161d3a56271931e9a4f496c74a84b71a4d3d467d881b503663d42693d25b1a4e3a52a5ec0ed297957a67258b31096e2afa615c3a5181a0e3461555e5a99e084c6b155e184d6504c16a542b802a50aaaeed3a50a7d34fe1cc838d074e34fa096c135025a00baaecd4472b6d518ea3185610aba37e2350c6a105a9575e3c383e89f633ec483c81b11eed5736ae683a507363262ae6cc19073230e2aa8d551193544fe08790cb227e0b92ae5c4b715cd1446288821c8437086c29f55c3869a25faa32c22d28c956fe12f82d4857f0afcac755bb85760b52adcc3492dc9569e2c581e2aaa709b413795529de33bc4437559bab363176ad08c5d1f1d568617e82fb1f3d566e800901106023e323ccc7850f31566603f826502a20a9aacac2312b2929d653a9610ab2f099c19455938c4a099c13c558d8282568aac5c45f26be09e2ac4d1db05c923c63bd88f0a14b08643ce882a9e6b42942258f34ab03107c33d849aaae320ac24e867b086555be54e9569944e20aaab0d4ef03c1557eab5844b27a1514e36c814128a614122bec57d1055556e2be84a0aab3073c0e28698aa6f005ca9b4e339c6640b42ec9028aaaf0c6c1b6853eaa972a742505541896237daa9fc6db027e54faa96c3cb05c93b060178a9d1d812d165a28b4ca9032a740ba849c9d4f520475343df87be1f2a837c56920de154aa95c2050b5554a651590f6a9070734a414b45968a2d2aa93c0a300c301840735515aa2a2dfaa90cd31242237a26a8c4b7095a3542a31d4631bfd54565c08b2d0efe2ceaa85c92109f554263d686feaa0f0c2c1aa52ffa5fe117aa7ec037007a3bfaa53c7e1276550b6106820503bd506e105836b0655503e6b78dbf0746311a799cf61203a3f448098f1327661f847994b45895612dc5a245139b7e36ec2558da4884f14e427184270a2535de2578d76a733108401749cd939a2fa42578c00a64b302c2b08b96919719a4465528b8ac22e1a900cf230f4e1ec47004a9d81be2a728c4cf691dee4ecc7ac493da3b624f28b2c7870c152a5e3c28a969a6706bc7cd4d2789562bc236ecd271a661b746f550c7884a431a89fc6b3237943f6504832aa18b2d7c6df84af1b4941de0768f60a0e357949954fdfa1fa52627dcc19d0aa13eb68ed8a5a9f573e6c18090429e6738cca4e4883910625ca74ad25b15ee12bc62747998f1a1e543cc8e949dab43141744e89a0363e3c0d88f609cff04c48bc4391a94e197210dc64b06ee))) (q (ReplayFast.packedGroup 6 0x30f20efd1df03bd3fae85b8ca71fd630426a1cd4319c659846cd50ff896212946e350f7890a43d485650b7994e44b464950b18b12438a856c7230896362a855c60122653d2e21789a122693d167a2844b087e3cf27a2d0ad08823d127a1cf4b08963d0a7a5d0b108823d2a65bcd6f188e36c49558dbe995f32dc64a8c13255632ba658c68d1961428e8178fd91fde123481a5065aa820fe2798c7b324553a969228941248a1e5a615c319185532269248155185704ac10e441388263b4206bc14f01ad30366068c2b191139c63c08354974701cc1688ba28fa31fc4a26853e87db0fb402987d0984b092c2da4a238be609723f4c9b5148a1d8a30ac7e90c2908f611e82788eef1ddc37e4a219e620b02501c96b086524be924931708690e261c48d908e03183c380491d8cd2441a46ac5d70d1a235473d4681ac5241122f0c5e1228917561288067005d15f6859844b21450e266bd84ab1b290aae14e8f12847b095c00096e522fa24720b7c7231c0a11246c54133814e476c1ba8e708257029c1ba93c92715021e8ed868080e7021c03980c700e6477ca974073871203e4039411dabb643da039c16f079a08f4155814906924994099812b14460e244948a211456023c17082651e0250440d3837509e613b45019489152e1e54296941f059a01342978529015a04740ac857d08d61a7c2ea923900e60fe480d407385a203a4039842f182e12c44974073a95a01cc809416f871203e40b74a378bba198488190fe885f32648928cc884871ccc12142fd898a30441cd8c9283471b2c54c416f834606ec21781330256288c11e84f302f614bc296838905a20b3451b8c250a5a14bc726816f02f6146c13c825723c6000410e818509e613b40bd811f0a5e14a429681bb015a480417e81a712ee0fe4ad6955a946f068c21784f302f614bc296851b023a0b4451b8c259de655b251bc27923c63cda217c389034606ec2178a36898b0e641d28c32885f08f408e8389034614b4294852f02e60d3453580ad1c720cb4168827501e60b1462184c524723094ac48375034e446c80f842f1d171a348534c25830a3a940d38e8b184a272c1138dc11ae632b46df8d1d19d6352cb23868d25c53a961fc901b09d62792262cea5098a07a42a04ea59d4a58bc80e901f0d1a351c4ac8d189d4b461c54c90f5151f13ac23f4a6b84ea38220d1c38901f20b3429681a2925f460c75241a3871203cc53583b5079614a40958133023e068c08e82d10a5e388c0b784ed09e64be40c2809d2bf2069c510804d01e60efc1c180ad05a203a48328a8f0c7617544978e4d1e224e3c801492f85a242ac42e84b11e1e111c813892f067a545a855cf11088e400a832c2c501e602b4168827926be3cdc726897728e61282535c38901f2068c297852d07120b4497c8a3683470e24079838901f2068c1c4809f013a02b408e834d12d2046c4a84073806e442c8a0807292ef25dcb119288834705ec28d834d076a0f2c2948353071204740ac852d02e625441da81a7070602b413a826b018a068c2e3802108663cdc5388a6b133a53b452441a3ab060ed40cf81a72bf20efc074802f01ae161c23f8f810346399cae2807927a13e069c4842c8d03512c3408a5a9df33e046c54389810e0e22765c2cd077d28463918e05087a28ea1c4c2cd216e08f41c4813302563b2c508438987123be27c0c43f088a3e04855829b20c942de04391de9fdb4d4480e4389810e05ec1c44c8999120e3c6074feb8aba3292778ce051b161c8c51d8ef129453ad683a85e89d4f478c16094132c2915368ef91391d4d10be6de8c472c8636da1c4c389085e0f740dd442f871206ec12a825323be25a208cc119085d1316107820d0a99068e10783b5077e1d640cf81a30d8e1b3c3ae802f144e13122a6d1db2c4d1316a0080d6885f02a42a684c4871309d41a4834d0a5e14a4296851b065a452408e82d1058a3ad42178f37091215642c3856f24724a24525954f2a860e2275ac23d023a012c00f8a10823b3ad4063823d023a3ad40438dcf8262373c274948e9d6b021c75a4f978a364f7a75aceb5008e08f408e8dcf04160b3476580bf140d3b2e129825512d206ea75ac23d023a59b46e749f9a63e27e26e7c4f10305110e6c58723088628ea2e1c5c30b7618ecb294d31a3c609e2694cd31184e157c6944d2fa2be0e841cf8c70823b021c08e80c7023a04c47f64d1f987e41042ee9042987f17642eb9044823b05ec08e4977aa9e57fc5254739a63e45b414987390a9d1d9669681ed894e347a08ec2d10a5a09d426f818102e614bc294851b09d20cb4277823d069a0d24162811d01e611e40f689e50ed648e480f901b0eca429461f8eb507f2318c79a95410d7e332485994ac8ecb48e49448a4b2a9e3ad4b1195d107f221947148f352a82228420886bf2a4107b607982d107060efc1da9473230a0f2c399931f105614fc62187a12bf24a24525954f2ad64f44ae8844b10d20e2445f896c823b13bc11e82d12272451c07f91df1d4e04744f293492512292caa78e292c46574443488bf1d6a25b41c4411da3be0efc8778383019a0b44207811d05ae4a24525954f2c460894ae88869117e25b43b292891496553cb1195d110d222fc4b6838910ca22840f6843f1a5a48446f2496d92da571c25884a51b9d047608e896904a6) (q (ReplayFast.packedGroup 6 0x3ed2727ce4f1c9904a609494b0a1631ccca995097aac2079a7f5cea721cd3eb628591229f53098c1604fa784c20b52515ca2b06a93d5616a82b704f1263e3b18ee50e5e1cb400d41e5a49e263a06bc1e50332035a7a5c2cf06a93cc631383549dcb382c3b14d31a83e4eb2694c34f2e59284e1098a12983b0d3416a4c1ba6b234c260ccd630de1305e19c8d28982b0e6c1cc8106982750c416a4a218f0e08340cd8a20827b09d409e4c118d1a11141c84c0f889654125c4d6b30d1a3632573c2d10059299e88680c114111b2612b800104a21b222caca6716851076999851725fd055e4808156820f041c5c4807315ce14b42948c110966306209ec26f0061041e0838c19083a04f22a1c46123ed1076083841c86bb0d748a8453389d64c620cac22b0db20d049d441078a4a304408385271839041e0838ae7096a306c28a8c1526e23b92083c515182a14cc1688c1b0a4e307430787ab094e304c62b84111e6216f2037c3410f561b6433480cf04520f1c0a085952c364b54432886910c2201c45081ff118e05a498880970a86041c1ae806d00de0652299c53318221e1c60b8c0f1832304c3398c1b096a47445734f3186823d2a607c4a9094e3cc2299cc0f1eaa01cc29994b6981f2e242928c0e827b04f460d4c0f983204f46078c1a827b04f4ae54f558ce6306c2928c19096e2b9c039813d1711303e1688673296d04f61688c1b027a0b346078f55183a09c428b8c149eab0b44295813c9e970b346074ee5859e303a60bcc11027a12cc772441d98320b4457384b3182210742968b88883b304416894b71832305c20e8f4b1829305e3398637059e303c4b3849b08d2305c91c91829e970b441678c0f18322b9c2958c1d1e67370cb7a4f3198363b961688ae69d1736dc71f8d6e9c6701cc168954f24fe4a2452596231dc90a4614889689c534b0caee45cd8b9a009c23a4cbd8c820a0a65bc483196743d4b5041ed80e60b4493f954f066a07b4546967c83db01cc168927f066a59ec0f68d1693cf295c52484b113cd32be3c3915a992b4cf46984c1f875a4dfa496c3c3019e24b254bc53f06361ac2330c74f0cc129ce5ae80b5189129beac7882a92ef32a458384b7194d224602b80e68c070834301488f878a0f0468347ed8a2a10b22c7cd9f01a6339226dd16d090d12962868538892332542558c9a87db46bc93883be82cf50346cd406980d2059c0efc4ed034f13c42444167818e01a409dc0730b1d035e0dd812c816343248b7894080d309d406b8a9901ae01a4058858d21c502c603480d7277601a406b91af059a0ed43998383058a09acb36832d00e60b44058813b149604f40b38c33133a44b42ac848928e65be40d3840f06aa0b7429c943f1d8104f626d8c10827701ccb0683b50706477c168813b02ce04f4aa78bcf1ade485c8ec96ad2b5504f6399807305a20f4c896886510d215642ae8807102e1214b7c90f51b1614e44f18db117ba1a3409294d903be3ea209dc13b28ba47647f5413b8962129464d8cb3225a4764a1340b1816231140b38c18816301ccb068383216a1fb40b38d6d00e62f7c09282d11b6e29bc53980e907a621944348807102e223c09d848b097653647988891016204f20b3d55f27e242b209dc07305a203a493f842f02ce5364a3f80b103ea04ec9608559090a43dc2308a6f19ca367c1f684908fdb0ed41ab90b500e60b440748ca719322e9c662955f0f663b9409293f108963f247d387ed1ea915f6b20922a83bf0a6c7ce41a7a30a5be49f740d780d20b3413580d703be48e40d38437080e3ccc2b4c30b1d5d10be03982d12695069e06b8069085e0b340ef9239058a0cb40d3854da1ea17d20d3c07305a242747c78c1f034e049460c84db8962306a217c52501ae01a416682c50a4e2794882824503be48e4b36807306aa0c6c217909d21ea250415f848506ee169429f442f848a077cb3680730a2a15347c78e29034f530c5d040d780d20b3485883be80d3031c06b842f00d20d2c3db80f301f656b47d689e480d310bc0dd80d700e60b3413580f301f60d542b491db0632310c49480c5005e1cdc2be81a705be136c034854089b7136c2a0473788fa1daa2bec1a9124215c427d456980e60d540dd8a330656161c54b442f81ae10bc1668cbc885f035c03982cd04d60b1407980fb076a0d5498e807306aa49241da8733235e14e42c38407230a11fc87a95bc823b027c67740d7859a48e4765910304aa02b419682d1017e031406b834b0e321c3413582c501e603ec10d8ed523b656240438737005e4c141bf820b054e149c08e90971fd632dc745901e823b48e4056847d203e406c88d95410afa10ba06bc0c5017e48e4765910304aa02b4196807305a20d54860830b06320c6c62182c501e603ec0c2812b022e54a408e85690f9625dc21b844d054e035c71992cd05be069c26d84fb0ab2407c8838f4a92ef01cc16890d3287e4d2c4bb4569825602fc91c80ad195e425c2b481a705a2407c292911aa20f52b474592f68ad3045c49081a90ad213ea657c0bf247202b4168847908fa113480f91b120361e0c3c382a9220e069c657911ba2363a2c65b4caf9e6a15f43a48caf094e3332883c117124258da881cecb13c9108e6b6839f1889035e21180d6852b0a54817457d8afa52b20efc23703bd34be6978d990756) (ReplayFast.packedGroup 6 0x3c9e102921f153903d647b80f501a2433c3c792209e0f0e348ff4e438e66162c1d888aa9c6748248fd4d1ba9362d5a4a7c631129d327e3d587a51b812ab61aa8278844b0884111822515a927fe4ff908b21352a3668d8b31096a2afa3ccc799210e11047944799887e112c793476589e209d4acd46ebaba61f92324c06904f1144e7a88fb11ef206bc7d942978f3228f429c41fd84fa0e4c94941bf957e12c472541698f4a07f2068c27301a1059e7b48fef052e40720b0cc9f0905054eaa492ec81a3059c28c815302ce02240398161283e034407c848882c30224168928900e649fc03582cd2a9e588c0f6822b07b621944038169027e1bac324415381fa03e40b382d1011201cc93f806b0a2604e40a982cd1c86553c0df822b1496162487d948f0706047c0b0451380e602240b38513008601ac3b295d500ba0b342788519155a38ca3b2c5192afd1bae54687648a2709cc04481670dde144c16681ec8a270b34044807305a249fcaa7822b02ce1baca5d86e325121b4c206827700d638cc2c48773221e1b8c94486eb0f0a1b4c4fa851327521ae457a4a4d949a144a324d67d1a2d059e0b380891c8518b616880730c91084619d954e82cf0224168816700e649fc03582cd2a9e08ac8f5880710ca44ac03582d1011201cc93f8167059a553c11591eb100e2194548806b05a20224039927f02ce0b34aa78211045647ac40388651006227c0a08dd30c5a536a108c08900e60b44166954f00d649fc115816723d6201c4328a91225636da0b3c21102cd390e03982d124fe375e19d82cd2a9d084687f8210949b29346ed84b11bad06fe115839b2d5206fa537c0432205290611a8aaa8e6b3c1c2228f0288532f7c56b84b717c1109621287ad0f5e35b2212cdb90f6a35c2126cd6d096e35ba097c12f0cf6126c21482a92b0217d42979364825f09cc8748a6f22be01ac33d882b01be084c066849b084a10a42fe860908220aa4ac085eb0b8e17042db94230bea02b49b292c9007e00bc0978589034211fc70784ef09be0e0c39a82d52532259c3d08a41252242941ea886510d2228445f93b52326403c126905b208e41746129060849b093480390090b6a4042520ca411c863932520d1ed22de12cc520516f9d7e4042852d52d2015290611880f10ff222f443385a310da4d3a39ac67b1056037c15492c9040a126c30290a5148219ec24d84250852560485285c70b6e0f8c0ee8aa10e6a4562520d1752e5a1d7c520515f8cf620ac102915f0f8a473a8b3c3bf2b35457e33d82a921d249c416a513f8b12383a537c67b0b8243d4537473588d2488423f84850e6a011c0d0956ea21f403421f90049b9f08d46e7468b80a200dc2ef94a3089217cc437930b271e209490a90d70d1608a4ae793b2a0db10f475393d49e97146c2194cbda1be32f2753c82910ee234a716c52906a9305e076910e93ab05d4018499f8af614e2350cc63182e2e4216dc72505b51846106820503c10a9e0f38106826f478ca0996eb1d4d00b608d8045005a511c8368136805b1a8408d81cd03860064060812d13aa0114a4184ed03ae494c360813109e613c427182a7006200b423f8f4b0f7e1c6c5e38d2b0d2d0a9e08d81cd03860064060812d13aa0114a4184ed03ae494c36084f309e2138c23f861108be0a9c5458d2b13b638b45228475237a1724a0882d504ea267c9004e2d80324c7c7ef85530f1a43f413a92009a571e3ca4c9490854f046c0e681c30032030409689d50d82075c02282a728c657c40a895af227e18c492f461189e213b423f86a10236073400c80c1025a0114a4181d724a613cc2718e2d26664c1caa58d2b21ea1e3c30891bd02a2462c92f862f0bd138b627686a1023607340e18019018204b44ea81d724a61b040988539287e4cca350c11b039a070c00c80c1025a2754022948309da075c92986c109e2138c29385252632474c94087830f0e5264aa586a11c5a5252350c6a104f137de6fb96c2a1a30e3442c4f4ba2ce3d2a350c13100321a84515505f8ac24e5a695c01902360814109809b01c604b4a734bff9a562ffa321c64320bd42360a883229efb2d1496583a116c12ee6a8f951b096e3df419f8bb8929312dc664476790de21e443890d70fd62522107c1d90ed5046e27684f1015a046c10784f30f261e2c3b383cb07923244737507d84ee04f49b0420fa6a6083c1e481d712d141e6846907f20f21d2483e4d2b9bf20ce46954a5fa1a216146c3469f84ce1a7a330c5df0cc10afe24d82bf09390ac6158827894af544c2414a538416083c72b45118a2214fa4ccc1bb0706297c5298a57289e26628add3751fa14526346900ca28f5124acd5145a7f2566a8a0ca2922e130de61b96c4a26b09f486646f781ee195c3d58669072a1c9c89a86f70fb907f6334865703f944d639387ab2672239c48686910df21d42899c07305a24a0a06ec5d314360372731ce630871433639387a70ab643348ff4ee99ae635ac7748c32a24b009400a828713b526de4db91e2a237178c9c8510985aa0f7413c510783b24c62228c05d08a20232881c45b011943deb158324897b5c7425e506d82ee41b2873c13b2bb1434e3729284a183075c09d94d0a0db01cca754cb181da32c24e4c0f5139123762eb861311ba44227dac0a91dbd16be2ef84450d1a16ba17bc2f720da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ee3938d3aa2e3192c32f4fe9851e284c4a085c10b9205247f4516f8f2e3a1a819d033205922762198495113945ae3149118a2bf066c1d681e2a2b34c1c16a4aa380e60064041807d154545060ed9156a277088c47051398ab24c62891c08f2799440e34684c6a1ff0e3c90e50fb86d22a5a305d2510c163faa873c01905aa286ca1450c185720b52804d16d09093ea671b85138a26041a7c4c4ef1f513d3e804876a85373d3c14d8f88a13754ac92550938cfa0b5282ad4d512cd4026a4f87629f531eec2c087630e6655cc3b58585076919f633e8fa89f6b09b49ee808c93a705740af89d29f5b0e9440c49118ce62442699cf9b007a40a23bbcf691a664072000c0010eed192600086488a2300042884e638002398a76fc0011dbd37360008dcc9e770004aac4ed380024302764c0011f6910e600084389d6f00047d649c980022722714c0011c5102c600080b09d4b0004752413b800204ea54bc001152d280e0008a02985700046154eb380024c72644c001191104ce00081328257000409540878002021a3e8c0010fa13a7e00095889d3b0004aab421b8002086a49ec00112793a6600094de839300040e44e9380024562746c00128013a1e000938a9d030004a194e758002476a737c00124e939ae00092de8c8b00043224e6580023cea72bc0011cad398600091229a430004690475f80021d7a72ac0011d651ab600086ac9c4700047114c6580023192728c0011ca91c4600087109c9300047284c438002310a4b8c00112e12586000896089970004265408f8002023a4b5c00112d5259600089648b2f00042cb46b180021ac24afc00112bd197e000865e92a300044a8494180022502708c0011da524e60008938925700044954929800224a248fc001123d2276000889c91e7000447948e5800223923f8c0010fe11e7e000879e8d830004360469980021a62303c0010c0d1676000859c8b3300042cc453f800214fa10ec001043927b60c689ec9aab000416880192232181c83a450f9aaa38442874d558a1e12cc89d4d399a7235541c38d7c9c8b113423f443b887628ea715ccab067e2e82706c001259a00948494c55995202d46234c1781be04b25e0c78d1d392d8e1a0962c9547000411a8c548aa308342a84a0182821ed4ad145c78866171c017490ba62655a2465cba7175212dc56642bfa60e43d415f480992ee54e4588479d8a2e465a034c00100d11e4e7b69021053a4112177c2ef05f63e2a0c1c07d03051e2e03888090ff6499c962476f8682595a3a8c6731f625c0a30ac55f0e4a218c47a916a8b6b0124022848889cb1dbc3a843cf811259b21e6ca0108d24f121e5c33f29e90f2610594dc84330f1c465400184320002103c6f91f3d000630a84f109de00041e583c9040e0edc6488ec91c920bfc75b42078c2a13bc3c9878b0ec5000600084ef0c29046e732947e800309cc10386151d32046c74980010be63a7c12584e91d1a137c74385b508f23a02103ce2b1d3e046c74980011c1a3a64019868d182d046e08d82772272081a10cc4e90c29081e74c820704ee08643ce83cd1056046c1e783cb26de18547158e0d1cc223043f988e309d238ac30a8e8d121613bc74f43cd9d320f341e783cb26de39ac08d8e2b20aa21121e6c6151c62046e30a8e6b0f261e7410c878b08fa11e41038aa31056046c74c8e8d1d022d8c29e8e8709ca3a7cb4787490b7d046e30a82190f3a11e44158277040e046c8aa827500e60b4473583cd079207b4525927f024a391255dcabb17822fb2735c4070c2922be5999647170d089611295ef115d081e30a878b040e4d8a71cc07d010600ba0f2c5df053607949c34615a0123a4c71c82730c2a383271cce6b000217cc73a8e6f00e6426c71c50a58bb64a1a737d009079a0f245de92ad1cde0f2c36583b6955b12c45df4615a012000473a806b04ae0f341e48e93214a03a403986150de62ab2852ce75201239bc74990a500d6000412b83cf2211429600080370d063e1284dd3610d06330a30ac051006e176c2f984490c2939be84d8e391d320a74737509b9c72426c74c49fd8bb627f284dc3cb079e426c31e8641051e398284dce750076426c608c5db1821426e8048e92a0fb014407495f4a01309dc804913920f940260568e389f8f1be49d842999f3a0a647c44fb7a01240aa7abc407266506d654e849c835f06bc7db8f57036a3f1a7c2c449261506be84d81b3035e3e1284dcf7f03624282845c40715cd3ef62ed9546982f112c60b47359f7a112c39a4e85a2da43d470e8e84a10f111c4694ea5a85a3a92804cfe50532404a762c5870e51284eaf38ec485573bdc1558f1c8eef43d44a090632bce284c29f4307860e0c0c08f94588edf1dbc3bb4feb94161da206ec1bb2281009e01380dc94a708345294ecd81ca3faa750c3cb1d990086010900889ff083427f479182361e42228c04308a104a60a28128827b09dc09e4a138f2a284a394c3af1d41187630e85a10e51075611381d4a0c302248aa46198112186282ec045019627060e6811b1381133e08d90e6846708cc2d0960d00e6565210ac215099d131e2eb84c6a0b744ac9ae5047807e52021c8c5df07213b161e48ec48b271e9c2c950098026496a7d9c11b29cd3ec62fe945091db06ec4764f51a2664c32794c6730c561a5a441c8832815) (q (ReplayFast.packedGroup 6 0x155c283970288af13a422b82cf04ea13c413b86350c6e0b4400c84df09ae34c428484ef148e459a284c2d1003248d434e853889af0b1c34a8693059e09d427882770c5618d430f82d10032135c2df917d09de291c284869d9b9e540c73f45bf89ae0b1c34a8693059e09d4278862b0c6a18dc30f82d1003214e427792350b56291c10085098a1216fc1dd959a8b7f0b4400c8bc11b89142673283bf0ba61a7414744d78a36145416880190c3e18dc31586930d2a115c16382cf04ea18d430684ef148e0b44284884509ae11e465944d785a216fc30e88450a1e0a2c43483a109de142483c80191c6202b41db8eeb0da653ec96d878a88af0b1c34a8693059e09bc13a84f104ee18ac31a86370c3e0b4400c860d09d2137c44c84ef008e11e4b918a4701962b143a885b32e0648d4239913f135e053ca9d850b070649ac77582d708ae47b437584b309ae2e9c64c90dd19051bae5ce8ba1195631fc21286ea89af01c42598ba688af0064562861d003214248058f1109ae54b445784572cae591c3a48b2b05b62cb226bc4d7269e10941ed886110a659ac5588ee725e52ac668291271a29135e03884b309ae2f4cb238bc2913313a416386950d260b3c13a84f10c56187c1688019090a11ac87a85d3239e1fc4523959b05a200641db8bc129511a6e44c869a929b2ac49ee94a48dcf417c4a644578ab2006422b8b7f15f6156c5bc86e72931417e82f8b7b0aba2e0284bd239212b46f46484f3984022972796d335007e4d94a72882d0d313ca690685d297fb293c4af44d79806302c992855b09ae2ff2781d22b127200944958e749db738dc9ff8b8d813e4b22413c12507363e3a06ec2cd0d9601cc1aa8319144a209c07980fb09de09d413980dc959342547ed40dd80e60c643558e870f2e39d4adb80e9004e1d04062858701ba013456481071c12560c5c68edb1e3a16bc78d4edb9e5a3ce40d98f02971b4e3c8138f910366404a564d5831f6e38249c794ac952f4bbc84f85389467054ca2e482781f603cc0958c428bcf0f8474342bb904e39ea013c6ab29de1d843ae8759004e0aec03991b10bce283c0aa8c43144b13bc9314a0fa17214e22f3c2bb004e1aaca7782550bce28cc62145e78ec2179c22c84888bcf1d8415d8089213e11342444027804e1d848dc40278d565304a778c43004d0aee27780270ec212220fdcb97067a2e32013c6ab01b20aeca2382e90eba1d641d7859b05aa07ecadf85e725921b3c01345e785760ebc35580d9288e0ba42cd95bf06d20b54a09875d0eb207ec3b082550d721b3c3659075144a009c33c920f1d3a4a341028a0d0da616ac11285e713ab4c2419e8b448bcf4c249d48b448b370aec3ae82550bce483c2cd867120e923965648aee8bcf03643ac875d0576321ca2390af0d560ba41b482550bc61a4c4728e9d06423b6c23c89d485771aac06c944705d5036635586b90b0a1b2c2bc83b307620bac1738025003e053406c85e71cd611e415d920f0da60c8450796ff26661614296861d0b0a0b8c5a2833d2751283e09e90ae8bcf15e41d880d922da1aac175802505ce4fec3b096b50eba1d641d99097040a179c9078a9706420b0416a90c104ee259a2f3c6ab04aa1224a4885e7144d03662bc86ab07620bac173801f004a1d743ac83b301b20c6c54b8e290576283c36790e6941f1aac12a91c485770aec85895ba81b31aac2bc83b105ce0bac0a6801f004a1d741d980d91cd649149078329141e0ae4add8f2901cd49162bc83b10d560bac01282e7029a0364735892b04aa1b3c76d492b85660a3206cc5790d560ec4175801705ce053400f802527f61d843ae875907661b2c12a8a41090e179c50780d906423b6ca9b828d058e24ac13c50c189de00c2507c6ab04aa483c1948a0f218115e63678578a16319cc0734579a48a1ee42c590b1269a162c92287b921624fecb8786ab04aa49447f58a0f0af2565a922c58b24b6493c922525b8d5608e4394925305d5493e16a924f08f243a42c28f56a4ab36bc7838d44a49f11fc16a80c9018232bc36585850d5609549279257056646046a6925509c22a2a92ad307152a107c29c524f8d564fec8b682e71c1e358a4dcc07313720b52922c4f303cd45661688019141d286e62b9158800f0a940038a1aa4570ad4af3517b841a50b43b081e093a745ecb878e0f154503de07b89d2843303dc10c492d81ee24b255cc0f71571487607b928e9ddf03dc777521581ee4ce2464c0f71191203607b880c903b03dc40e481f81ee207a0ffc0f703fd246e07b891a919b03dc46648c781ee231a3c5cdb916fe1e2c601520f8eba1d6429f5201846a0784a47820d154645f24c7c733288925de3db898e901320244bb84b3096a33123b3c0510be61d9a8ffc059257547b65828b0f16062c34b5c9254841f075c1074c1f8be23f524dec7ad159a08b409f83390db647b48ff88bb2d7a156460f8b152402041c09281652af6200c35c8849137a54d43f252018ab2168400c972d076608e4929827504e60b3c5b08809080e117c97e910d2731307eb5e8559061624942ad8107161a307c3bf8b02a3ff1eb41168942a3db1eb41168943160a2194b7a51db908a0b44a2e51d98742143a8e7c5e3123e174a8cbccad162a01c45d651938136027476f518b80b2015c4e0517580761002764c0a51d91) (ReplayFast.packedGroup 6 0x192601394568bfb17f43244b6384562d8a529c20114a504ce1068132825708340954021803e008227fc04509fd416e7c4965a8ceb0b4433a469f86921a7a82cd1d720b1085610182149fff11547cb4d3fa88234fa2edc5db27b5055e0ab853e9f170f4482d4dcd814a373275bc7851d6d3b963db8ee482670804099412b840204aa140c2812be125764ae959a955b296c190893892070bcc17f8f8a8b6f3e7c7ff82f106c5153e5568b5c897f1b9c1fc84b51bed0b2600c933308d212fc92d85b7081a1204481878f2442153c64382c8920711a486796dd041a240a92dc4690342265cab7840f08fd2de62668b789edb45248074f5d90561e3c8f241f5a98e5a820dccf5f1eba3db20b2c8bb1172201c408816503ea06e22a1c0ad0a864772927d12f12cd491639196a102be0a6a89ed13d1ac548ae2778068a44f027cafd520d804a027c4ed51ff9eae11fa3c5c2d100321e2a8f6c33b067a302a8f3c2ff1f39462e01f8b8d28aa462c0e151cf965a12c459751c59ade12cc6c7517baa320cec19e8c06a2e308ec93751699e021ba4a084bc187b247245e04b97972e0cec61e4f5d85e63d728afd625003206d2892c93b1e2a00cc7b1416d82da47fa88dc0e3092a04bc2194e4b9e9e0efa4e7c3bf20b900e67b180391f2120b66dd8e3f1ae50b2e41c885305951ffe3d2913a81534ca4054821c8faf1b9451c46758cea19ccabb47d59c962aec2558abe80270074009882d01f2539434c40b787d600e43ea87d70f9a1fbc3ff886f016e049c03889cea1cb112401b85df26e620a2864d0c90b4210dc16682cf1011432625990c9067612c487350c9886e15d408384b10b42439c1ce912d0ab6432487250e799360b4458250e5997e0b4458650c98fbe03d4588868710894306064804a91132c4c2598cc68c97192c44446c9824a51ea30fc7b723c6187c3649716a1731b2c2c38976a0931c5c523870b209142c611d858303c5423616c8eeea0f31ae4034506183164ac282fcef323450a9e08f855903620a9a82ec4f109de09ccacd4e1b81a24cca0e1c1bb22fe027c0e181cd189a00bc70d82b30b3140fe235937aa0133e3c80082f11fed3ec680e8d8d9b1a410252cc1a114b135ee2fe8d7a9def529ca514eeb8bfa18ea773c81f107e0ab2732c149298130760398c1c9c63009489282ea9bc318e48694aada5f636f243fc233061230e2000c7bd075e0002231c46310fd14d629a933295132ab45444cb18066175c2258cb09b9f231ca5a49cda54227326bdc45329e107160e281cf043934be01e94e09a2b17042dc863a9a1b12dc5d34d05a91e45e2479c65f11e618ea5e1c7b713692c2658481e697831ebc3d48e0085370a6c7ce4b9d980e36f40388b8291ab1d2432088d496f3477c2a945ab8f0616aa05ec0bd141239aa1efc71907bd2aae07c8068927314fc1b6893887cf0f9c3e54237846e2aaa580cd2f244d2b1616a826f0cf118ee09e863a956304f416a4aad893614647d84a898bca58648f3863a948f3bb432f49bd831607fc42d836491130ddc14944638c7e225444488df0972118c2ad865a8d3f01cc00c85b70b821a7a4d8d59d1ee525c609e911a92bb0da41b146338472457a0a6c36928ea027c66a85c912560baca778e87002e05346218632927700ec01b8ef6922b3c44a4b8efe8c93114c88d4619803a4f4a2bcc33f1af5136e49d8aad1a1906662c681990d961edc1968ee5136a09dc26d80c728e215e42e684848af306642c686cb065a25da26dc01912ed0666196972d122a16340cc80c90182031c00c8a0909b61e143ca9251230a009c191826f0d2e56fa26dd72d01920304063858d1472486c13795bf01b245aa1e7cc5701a10666196858d122a15e41d881990f2a461401383cf04be0c8c109948f09f2136c6b143cf865a2454b9681990b1a46142c286ef079e0b5411b853920c249a48bd43cf827a42ba0ccc32d122a1634ad8878b065a2454b9681990b1a15e41d882d52b7e0c940139473201257920ccc3cf065a24542bc8199040605542c286190a7106660cc8025002a5cb4a4495b10762163419394cf004e0bac359911905aa08dc06a89711d610f3e1968915291215e42c689bd13620f3c1368649064e438c2c685b5189919261968915136208dca4495b1041625721e7c237076216341948a39064a084c1e7948f0082009c7438ef30c9126c619689152e5a26f42c682d52b7e533c4d88a38937b52242bc858d027a26f41948a39291e010413c49bd827a56c42c68267137a082c101895c937b1ee4ad88327004e553457a45798b1a06ec92890c903ce5224194812d0b1a5cb40cc93272b7e00643dc87691d524944397857920ea099c192426584ca423206bc23724a606ec8b480d703cd2456196972d17790b2e0c5827d059523ae1d691bc915f09cc034489989d62b9a40ec221067e559a3c5d12f027a259a3bad27310390c5618a92110be6378402a90e508311d467ac8fdb053a3f42375c689118d13963d286eb11fe139437e89150ef659d2375c7a511d6244c3ba46e3a6b613ea34eca8923211a56907932f0e211a4e8b8801a8c6f3e6417f903e8c6b1d7c4bb405f80be1bb2315d19f0869187e3c686e3140516fe259919c8aaf4cd48ff92bb00ae4172284c2d100323b0222bcb13160226f4587413d88ae04f226bc67308d2))) (q (ReplayFast.packedGroup 6 0x48c0a98ba9067e062464d8163197e161c091815317522174662822d01fe32ec3ef81f70c1a090c654844b087e445a121c4070f5a08b43ec88bb12fa041c11c83b324a6101c931866d221a32bc23f80c128c629120fbc1891936058c65f858710ba331409187ad01fe32ec36c8153175208b43ef93830b7a43e4a03811f082201ac2ae8107076623dc89f8b61195e12820c4c85d198a048c3d68153175208b407f8cbb26e20d04b7a8ca910ca101c47f87d90c1a5c120b1c85d198a048c3d680ff19761b640a98ba9045a05043de8a9f020e049419f957b0d7226d2091cccb10ae048c6668163191e061e1d7824282c7332c1a3810710ae21746628187100e058c27f418799960d1c083838f02a62ea40928123199a2174662881328d22f0c65f416382a62ea409280ff197608b40a088a902c505ae11685a3226e43fa091cccb068e041c42b81531752217466289250ac222e440890ff191e03fc65d81531752249445c8811116e20e445d88070ac21f0c116814113ba27640928945075243242ba92c102c605ac65f812319520cc40fb818900661cf46428901059a0b0c31c86652ac62c4463c82ad0d72061c3208756868f21746628347199a054c5d490c909fd0d1e4ac88570f86054c07f8cbb03321634365972d153e263c1a38cbf191e46ec642495990ae0e0c485c34f2701215e64d885d198a054c5d48857067638fa42bc9590706242c64d885d0ab2258465f819d264e260c666838b191e215c90349838f6e1b2c8c74961921621746628c9b0f6a03fc65d8153175205042ad8ccd033214ac08d8809023e56d24acc90b10ba331464d87b5078203fc65d8153175208b40a0918307b215644348959197e156c6668e430332323c08d92190326047c03581ff21da03ac588495990ba242c3ef80f50a562022485c85d198a326c3da80ff1976054c5d481412b46041a42ec85d02a62ea407f8cbb24e2326c9b88527199522a603888a8920715dc8e641538a52054a47ec90b2495054e039852d101103fe07f851b175103fe28b88fd01fe0b3464d40ff82a6022407f87df11ed054e28a8cc50a32332cb7a8865100e03fc654815300d639f49738c8491fb32a45888515096633120a9d47102a523ee19c953e81ff145407f48a9859a2c4207fccc5020e03fc666961f2192332c27fc52b195103fe07f82cd0a2a145c40440ff8a2a3314083812502b2326c19d8c151c7e15642ae8cbf0e62278c26683b50aa64ef47c78201041a13fc234896101fe2d8242ec5251951215e8ea8b6090970f8416a45b7a2860d8e1b189030b6d0bde17b8a749093301c9f98baa8eeb1dd437c8f4902be3f223bacf9f02be3d3237ecae115ca2b345698169159d1bee0c68ab88d0b06343ba461ba2ae17e611c819d13062aac0f14313a3d222a48ee42af8ade4b3a0c3c2af030e0ab20a5c71312e2467c2fd85f9241d051604f8e28828701cc100820b1f6645f2094c5290252022c6b68073169605140a18277096a44a48e24143828a44642948ebf028601cc00c89bf025200fc03e808b0302464c01782350a524ae416e885d202105160a182d70a5204a403e89bf007e44646c8823500e6006435c80d90d5658c47328929005e4ae416e8d0b10ba146c36d86ff21e236020a1c12904e6446429481431d7e04c42db8129011601f44df8131007e01cc0b8919309c249aa0a1c5290252446496c827304da34f47808d0b10ba0c4a094c529193226fc094827b0a5244646c88235026256e468586db015a1bec42e814304ea051496c8d3d22da4d1416c838d2afa0b1c6c38d8f2c463c1c30d93e910ae1a1447f8faf2aca1bf20a2c13319aa569a0a1c529223208d409895b902521bec42e8d911a161b6c8bc8145029636040a192d92c4e25720a1cd3d071a050a37dc5291b2626fc09491191b2208d409895b91a161b6c056833329d2364c1d3827b11fa20cc14f41298a3614a442592571b2604c44ac8a0d046a56e4106832d2232364468586db29d223ec4248905114601cc00c8d8125461bec16b84c302523c9c296850e909714a464c85290262256450691191b2208d4adc8d0b1a7a1dfc6c9832d0db60e340a1851b1b01050e69e81432c16213c42588a310aa140c95984c314bd25662948235026256e468589bf00e6006406080c92a0632646a68e6b132634f41c68958891f123c90a48ed91da077457a516b91fe23225fec01917f944660398529169614dc6b6925f0a6e14a403987bf027a2f1c28741ef8d9644640f7916aa4bf12d46c749bf8a52498492f83b11a7a26fc6c39265065a0e0c1a48d0b0a364acc6c08857109a582a92fc52924ca497c1a48d0aa4bf14a46c9925f24d234f292fc5290efe497a934c19b2a5d499e275920182624802932c1310b124802930c1312b65497e2978d90836b06d454e80a114120872555c02d09e62aaa92dc4d506a9483653e970c9df74b4c77d96bc93271e5c74f42f38e923d0a0dcc1b912ae0bcc4c951d7a56e47d28b4d169065143565af8dbb096e36fa7f3ca3b1b963812322c5c91fce1912867c445261542561c19094a0c30e3c8304de186724982153c0ad054d25161d489448a130d2c6f041838ce614220a3c14703053e1601b8f849f8f17647e34eb78f1a3ada17bd5a105ed005600a920c8073435401c4bc38d962f0a495c0a31255) (q (ReplayFast.packedGroup 6 0x17fc31d45518aa24602411c40707f1204e1ee810f27e20da40e7892b18560b923b7c075213d1c4e47f8a9a884f02b4076872281af0d040ac86f31b7638fc06b8559084e0fe2368c33d17d91b260928c388d87255480746b3827a09e22aac53f21561552350c34f0d4201d4acd46a180ea1a82353c453057d1a8635087c3069e0fa410186a70d664aba353c7c307d2080c1008e17270250ac35386b384de26b2353c10f2196296c35993a506fd1a861a790bc8cf30c0478f46458c9a19e20fdc1fb067e2e5a2fec66914d917ee0e28065025917460f38fa88aa71cc4459449181fe12ac2488cb51745144e25b8c7689a71b0c2ce407589e6134c29685e300ea006409e85fd09a6144c2e886ab29424c1c22e84e109de1c4c2a990c10c0612843c391d309d61b1c245845d086e04f413a82e104de2ac43198bb9201e3e3469790052006100488894fd07fe21e43f58f871faa3f3c9bc8f0a8aa709d438984d30a4a01d409e8553020e232c092894725c9154e289813d0bfa134c38985250bc601d400c85d10d56172422e843709de09bc7f985531f1a13ac23f900b08d21b1c5c886e71bee049425b900f0cae31aa2a9d51f2a3612dc275847f08d21b1c350903d1f32409c2ef85531e31174681f894e8aa75a44411429985323e3a289c5130bc61c4c03a813d09de134c31285250aa61ef400c8a0b1dba13ac27985170a5a41d423f8645068616ae9848d27129627322a9c0190da213ac296937d09e6122423f80a108ea297435394f31a4e4b2c30f89cc8a27134c29284d3027a01d438986b90c1a4c242968b450c3a1dbc4e644d389c213bc09e85fd0e26178c4b88d152b4a13ac2ff84d30a264c1c244847f002a11d42998a8b058114ce10682050b56154a289c075156214cc269c9710bf6138409e85fd0e2613cc03a80190bc6569477993332496134c102821312a510566978f9082970afc5454075882a174436384e109de13ac8d7827505a217f403987130bc60b340a58075275a14e49dd80c5017e144c928826f1471144e2f18649076a25a413783c8882b13cc275827721d9052e0a58d15058a52aa0a5c625257d01d627784eb00e613cc13a82cd0e262ef416885fd04ee01d421b8ee1029622d47ad851280eb138427582750ba20b343898073177a13cc7c691af00ea041c80581b30362204c1da931f0d9101d62e886c709c213bc275827504ee0b343898073177a3c442798f8d006a46bcb0682d10bfa03a42f1860d27fe5a8480282c50706052c32483b50eba02b405f805308fe189428b841500ea191423a87e70ba6122c44a8999143a12ec55389b393da26ca2e8c27505a217f413b80730e26178c27784eb0da2515c2e888f708fe122416683bf01423a14062923905c2204c5de93fe916b02fc06284ef05a217f42f187132b4a315c4b885ff1c7613ac68a827700e603cc23f8e5f08ea46c4270878320dd208e0af8824839339ac0e4876a8b4f169c4ec47218d86483a35dc807114223fc335c62723d6014c33542818192039433f82811056065c23d81e28cd71ea41e097052656065436c85d9274217c435d88d10fa621ec4118721116a19ac48d4abb86aa0edc74e92488a8b0c4c2a2853d24592ae62258fc4954b038c60b861094eb2d645af855b16ad297e2239416868f49241a34a5194520dfa51fc71907cd2776063858313ba27ae27988ae93bb09cc87147678ece234a4a2c3bf047625124ecc3e5049126fe02e8a02931f28fc68b4983859212fa4b0c4e90ed5187e1d48818889f0754a328f74887b17942278eea84c70cb448a903305fe3e4c21e8f9084c304c411a8147154a020c52841ef9a52161436587b703de4ccc2c6898f05aa5bfc33f930704c60984137826b0c3d07be00c858b03dd01be48c806e92b30ceca6c489d811e22724a2c58903c24784ad94901a86e56bc68a8696915305d4aef485da7c237c242bc0f91719204e63e9000893711e424d47df8f7e534a35bc55b15811a1e20382ae8a87205c42f854328d9189e1159071274d154636f86b6884f36ecaa2842716be43542568da508d215448d2442785a20f3452640d79ae636ecb7a886110a621941a0822d02b21eb437985391286347431380d70d0e14e40aa8a4d21aa036c4f540d782b214e437781551b7635cc71f85590fbe36fc52684b716be56d421380d68fbf36ec343c2d116be12b46d286871b6a26bc16b96d9224e352c16e910d0305189e6b996f510ca08b43d689431a3a1bbc0aa8627064d05f600c817102fa020c03e894114523904632479b886e21123abd53101fd155e0bc8556842f3b0c0bc82168ccb2cc455f84af157515d62ba84b3096a30022bacae109622b7a27fd53725763cec3cd438f8f865c5a1a3c349069614e2121c07305a22f540928c3a83ef071410b41238246461492882cd12f60e0c35c80730f2a1b4c29c850b18ae01cc168927f2512553c11593a282470b3409184eb0f1a01cc5de86ef12f6283a0c4cdbd068235ba0b1c2d100e6466c8bd84b12915054e03982cd1779048e2c3918481ff058c666885d198a048c0a98ba901fe1624b0f810681ff06240b18ccd10ba331409187ad01fe32ec3798153175208b429c961f0d7e0f2c08393851df6514c8798905023e156c208806b114632fc75c93112b3e468ca7b41898246054c19f8ba882c7) (ReplayFast.packedGroup 6 0x55dc87a8ea0973f48949ff4b3f88ba0b4400c8a66964f1abc22e865505a200645938a67173d2c9e32a8f5105a2320430e806b0e822cfcb188b2729163afc65f90f31cee32d2593c06b05a219543578c81167e3d441ed845d215e116c042826d058e325c2569525196e1afc0608de114722c9a64bc579196e1afc0608de114723422640c52b0d5d2e7e6be8b51095a364a1edc6af0a560b3c357845d05a200641ed8a6792ce163489743db973e1abc22e90af0caa0b4400c826d07b60ca453389d087b7042430e942122ca1ebc8d983db10ca23fc35f8c80973f46cc32a82d10c3a1abc22e90af0c52115422d806b0ce62f1c25082bf2e06528491089670f420814109846b246209b419492c7199a145c66a8b9f193a43cc64b4cd587b6219443488ff117e32045898cc7199e1adc6604ccd85a2006435c85e91e524ae2640d2d31536145c6404ccbae0604f43398ecf13a611dc900417182e22a8a662c17d058e48c40608cb6997f18747a88b3f11f6342a65dd091234132d66c08b47095a35d2616ca4f2a5d2cfe5a78b3f1b2105f665a817d0caa0b441678c2d1c9d32d629786ae99371be44ab4c8f89de3be263cc23f1fd1315e1b48f02985b09b409e943d0d5d305e8c992c894eb5c3426b46e3846a0b4400c950308fe087424a8bfc82fb04f40be87b90c5242bc34b86758ce2161c6aa417d82fa00fc16886e329ca1abc16780ad0caa00640358c65232603341638e390196224433a81dd178e402c94e87a1172e4d3c8e18a74972f2e5c4e941298966470c09449d389363b3a371c6af02fa0b442ab8edb0b12274a0bed6a10dc61abc16882c7057e05f2371c6e32d412106a46970c8dc71abc42086e326b217d42e0849518ca3dbc71b48419f2e1aba371c51b0d5f0b44357855703bd171627785c48d5f0b441368c170caa54dc1678c2d1e5a315c29c953b07064cd463c96a1191e0d8c17282e903d21abca86950f09f6156485b879b0ce6210437183be991f0b447968c8589d646e263cc2c7027a4e949e9828d12ba259c9be4c579c7a2ef2616cc1705a209b4a9b865505de566c71e9626982f0b4409e80190fbd2e36222900c955338142228d8a933f3d3c4e74655827a14944cf87c505a25c7c8f786970cde48d432a803f1c32321c3768c6526c9195616886551d92120a4cfc4070a5248d43e282d12a1e4cd4228813d171a016c64390af0d2e4b1c554866f0a2a0b4400c899f081a17d479c92369753006473991e5190d2e8e1688019249d225644a8aab04f12e5e28d911a95531efc9a0491f872216c468746a5a1ca4ee2240c6a5123e483c1f183b6834f15dc5cb848108e22e8ca4c8d2b0f06069c09e8696834f15dc55481a703cd2aa60ce8577174645cc2408471155252643c1878d2b3e12247148019081a13c42e981e10c2208e48494aa98aee069c5544ba38aee137c24444818aee3ee426f8480972f15dc2348fb91eba12042738610966310348ac4af58ab2143c488934e94ab08bc6d68a550d7e23bc3bd86db2dc636b41ce85d70d1a36ac84182c71e7e338a558cab11b7520fe1e88b96903f0f1c77340d3878e034cb30883f103d2b3e26b961c918b2bd456b469fa33614a4616460589ae466c0398b970b4209345a1451f9c9a135c2d0919b00e65334374825f065a3c040a4823522de03944ea44d7a36e147c59884251c9a466c34f814909ae04f4168832d172e143c8578d6d0ce65b748fa896713ae09b473f842708d24d545678c328a3f0b445cb8b4289af466c726832d2a76055409e82d10a3e10945cb8d6d118a19cc314896704da39fc619860526aa135c567d3011ad518161688ace8867478c219860523e92e5e8cd807316622e5c19e854e972f466c726832d027a42bc8fa826d233639340a4832d1cfe18a40398b31236e0cf46dc92dd189229cc33989ed27b236ca5c6c13d2e3d2cc6294919a95eb2f842578bda959f38946494ac1978e2312552c1311a0926fe2f885f320a5239647282f48063115422680310f3b1e74b89419faa6e067c63249af88aa14fc28589be91cb476442248c38a2a36b2371c58905a200644d78aa5030604b42508a950dc64302214c575085122068e784b3096a34b217ac88129950bbe80482ef1f1a0bd47fa47e989e20d8a108cecf0a4e230c10887e905a248cca658587249d1fa69998a4d0f6e1b2c2c3847f091202fc3f448c38a4e3b3c4618e1b13ea4ccc47b8a4a9187149c76782d111ca1624244858924661efc06087df08fe5c349fb91152b3e4562108c5270a5e3b3c108871509e6230c91987de918749fc99981251bae3e32108c5190a4e14bc461868326660b3410895e30d061e94aa7955d2b1a36a2108c6832bc6084434182cd2665230e2938acf065a48349998db7124a230c43591e915812b3e29785270a322b3c57a856116624ccc1668e8a9663149c588c2d1059e143a57ac5271b6e35b41a7920c959f06ac3d4955d17be36a40a08bf102352b061668d6e891b40bc7f7848d1fb12ac66b68b591b7259346d44a83831607fa364c6c917a5287669f81a293df48e40cd8c9092e354ec869853892ab09ec1504953a7da329a4a7ce631c51252e03a8068928f01cc1688bdf1ada33946db8d9f25c22a42495cda3150635a20abc01d004a055a45ac9ef1fb522ce8a09318912b03e48c545ff8bca)))) (q (q (ReplayFast.packedGroup 6 0x24646d545718a4e36f49388d6f0a522f8456785851b7e29dc53d85ff073708ac30d93a682370cfc40240f5873615c408d8dbf0cd6503c07a411b8c7615c41cd85151b56159cab987311f1214a445582fd023518ee1cd85151b560e0c31d8dbf2ae63e24294852702372f840a08d6f1b7a2b3cb03819516c6046c35c8865023e57242a0463b87060e6c07ac52901ea19ac1cd85151b56149c31d466ba4e20e6a2b8c0f5073614546d585670b0a14a42938dbf0ae20e0c98c863b9b7a1e8c5f0822914ee29ec6b78acf2dd2186e432886b0d7515c62c28dbf0a522f8430d863b1add0f661618ce6873719ac07acb5b059a35bc1cd8dbf235e03d21cdcb5b00e62f8402d8a7911ee062207aca79059a35bc1ec80f50736311a1ecc2cd1ade36dc53c80f5188e01cc5f0822d0f6a0f64434881710ca201c398857100b6256450080ad16f236aa335c0e90ade0b2231fc5672631062611587a90e820f44a0783d910d222fc623863f07a21d0411587a9281e0f6443288ff1142201c43581888c7f24946db463b995208ac145886511fe2284403886b07a2062653b8a7b0a2a36ac2938dbd031219aa2ffc5151b55177603a82788b8f016c13c4563a04a43d47f24547859a016c13c82d1146618e4800849180e60b44248919c8a2314ac7094425858a4d7a0f6c07305a210940f643cf879e4212212c52b0fa90f3e02d80e91e564e7482742a98ac646d20d2c4f900d103f602d922a81f3016c4a54089818a0222068c5070a81022673a85d4810313bc4b0405b84e6016a03dc68d219d016e02d807b0102069404480d101b603f428883cf055211b407c84250a32171a212c5991cea0d8a07cc1a50112016c28883cf2bda03e413b870f0849144607c805b04ee1e543c38a7d084b4d048984237910628ea0d2c52700b703e40d2805b1f05069607c81a500b6498a0dfc807102e25620d2c0d100b6022413b806b00e6069476782bf01f20b348cd85391cfa5a842ff41a5811201ac03982d1059a08dc0df85dd0bfe06946de8be11ade34646df813f0742151a0d2c277201a0b34044888f084a01cc29c82d10f960b1407e80d101b61a240d28bdf1ada29c46728db91b76345c54886db2da621844638d450e3e1c945188daf0a225a9c90941a584ee403434482cd0112223c212806b00e612944e496d70c7e069431d90dd1ae1069603d80810112341c50b8d1d1c7e28bc0d28a2c8c7f01ec040808900e60b444ba8bcf145e06948328e3e8c771b6c03d8081011201ac97390dd100629246b988c71462069469d45ff884a2e846498cab194e32b463f822d1c7e23ec3a690dc8bbb02240df805b04ee40342229002837f01cc16881bf233508de0448073024739f429c405b80b618ec16685ff01f2177403982d1037e01cc021808909d2048c29c84df09de09dc4b88d312b62099c2fa840d08d611b48d3405b8c760b3407c8043011201cc16887cb0c7e13bc29c953b09e213a4128805b046e267a31fc63b059a17fc2ee807305a206fa31dd1af059a03e427884e91612273a2ffc5dd011201cc166919a8bbb03e413b900d05a213a4807868d01fe0b14231ccb30909030eb4c93b2817b030c05e413b818e01cc16885a1055e4ba493f813b10310d8657784b7188d0a9e07c8c168127417478980931ec211f423c901f20360d842268459054e40721b0c4f11f1e024c7b08479202e11f480d901f09de40841b0901d0bca137c80c8a510c7617fc2f58c251fa10d860498f6108fa406c2788f8f09de408480f87490bba11e480b863f0d1a196c26f88db0d364062153c68d0bae112c80b90151a82118c43e4093a03e024c80e80ad20ba3c4c6588fd109e23e3c1b0901708ee406c4eb82a686c3024c80e905d1e2632c47e8868d089602b483b8887202a1134b89848b06c1024e03a902109e23e3c056905d1e26407c049847720ee406c0f38e890ed61d2457e8073173209d40af9000812701d4810901f0bba13c47c785e508b241747898033202e137c1f780930c7e4064528863b0bfe10f42f58fd12d22092c4104a5180ea408438d82ff20010a9e84e82a6949f09cc06f48418f3a117a3f0c7e1210d070e02281c28cc740742ed901287ef006401f866314a101f61fb813d10825234041807d059e05f432a82d1058e42bc4b3884526be060c52784d712c62532527c2d101be511c09e82cf01be1a0c1df89cf24723dda06fc0df027a022c53a884101be022c1678a4f164e05f463e4b2794ea037c04583f784da0fda53ac0df05a2022c0be8655108a293c06f808b0ce60b3c09e8ccb14e9293e06f82d1010601f452780191859293e32a813d01be022c0be82d1059e21143398bc70f42020c00c806b015a5c8c5038aa3019a2e5c58391c3192522a6275836287b70b440be86551089042e8a282ee81bf0b3c1ed86af08ba42bc22a845b086e1a0c085848b0ce60d4498384a1057e037c042826d14722ef465b93ff200a400c0eb8f8d007a32ec6e5886f265a4132085c65505a23204593810b06760cf49eb410b967e1d041ed86af08b6293c1638cc5196e042c2c488a92e1d293e1ed86af08b60b4400c807f010a0b1c5278cb712be1bb40e88b9e967f2c9c64083db0d5e11541688b3f23da16244e8802d2bbe22a4acd93ff09c2052a454d5df08ba18a41688019076e074400988a9058e) (q (ReplayFast.packedGroup 6 0xb3406a825100e6122424289d707b213c41df909d2366174206ac05b01aa0b4429391d10a4a1e1497c815307db016c8a540d581aa031c47c91af07da135e91c900081ab149c02d96a5220a477c06a85c70a4a47442bd8d150f063e0c2fa84df143d0f3e02d8e47079d0f5e1e18a82870f39ac1da8733077d0d1633b867b24f90c5659484af1a250c0e02d80190dbe57b492542e3805603d214fc30d00aa288a0f5cfcb1fde3c347c28fe483cb161c3c5418982922c9c73f40d788fe5024244402b858e00ac0c483d109ae04f4168868303ca0e0c2cd886510c2211c41c829f0c520b8c0f58159246a0e1c06b8315068a147c18183d68a3f07e407589e887af1dcc3aa918d0ef61b5c36a86590ca60ab430989f713e50c0e35f838304f652a416b8302870f147c14f41eb85c604f431482d1005606241e884d70706166c4308839246a07ac58c8b07062a2d7c3dc83d7178e290cb308b52862b2d6435f893127c6346c5aa41eba46a0b8c09e8629005606241e884d703d62f7c2568bdb0ce648844b38bdd2cba035a0f5c189045e48d4171813d215e0b4401583d109ae0e0c2cd88690ff6219447f884d11421a0c53c8131046a0e1c28f94cb076e33ac416848b0336033c2ac81e1143202b497a851b01e24f7452a8d1d2c9607ac2ec83148a3f04f43418a7914cd0e1e91a83870e820b44015818907a2146c558438783120f443a083b7033608d4098822f05c60b4401584d70706166c43487fb0d0629e4896855903c202b4a81895b019a03c428d964d14a90b8e015818907a20e0c17183b700560b8c6e082d116ba06241e884d70b3621a445f923525ba36e448186b71b650a7e0f2818907a204f431490af077e19d44b341e5831207941cc857083cb0794015818907a2135c09e8683203a147c14f93ff04e62aac13594ad1f1e2b2401a83870bff175c80f429f85a200ac0c483d109ae166c43188330a3e0794056827b053d166e8a783d3045e2d7228fc1e5015a00ac0c483d109ae0b445838cab18ea1ebc06791c3200204f480e8aab04d63e3c01a901f01263f4403d901283cb00ac0c483d109ae147c84e81e5200215c61e896d90b360bf20f2c51f213a06241e8857103ca5b642cdc38507ae322a0f2c5710356147c3418fe3203e024c7b081e5202515c628f909d03120f4434182fd1fc6407c049864104e644941c890128a3f06241e8836505fa147c0c483d105fa00ac26b90008a3f04f480e8683012609cc135912520264c2c7e84387919e420c0ac950686cb43d4491434583120b4458387a900560f4426b813d137621a445f8629246a2c1c65391db0d6e488465240d787a2370406b8be4842316243b6913f19dd07f6118822903fa35b20c4c2d1059e2d0c1088189045207f62948bce831308441638189005607f41678ebb1ae235cc3d182d1246a324cb6c8c33077e3894470857b240e35aa108c02b03fa0b3c6b98d7105a22d0c26b813d1ada08c4b6c862915ea50720c4c1fd059e35cc0159337042235b469b8ebb027a0b1c66f8c9304fa43346b5856f031218a4488421183fa0b3c6b98d37027a5c7c1638d6919be324c5639235186507f616782d10f7204f40fe82d10f720b1c015813d0b0a416c82a915d235a166c480820112d107f65608d6c80570b4429382cf068a0d4c30e834b065a07f4015813d0f7e2f1c17a898f2e1a4cec33885190e2a219421693eb04221c145984345827a1a0c53c87de83fb04f43df8bc716210626168850e80570b3c16881ef0d9600ac0d140f7a1ea25a207ac0f50ae206241c38c472d8203dc65483a5203503de1c3851f16b6315407f85711b6e147c5ad80f51b620e1c623838328da12b46d0880f114e214c1b280f72d8206242ff8dbf0e52351c395929303fa418489391fb04f6339c68c82d708c20d148808ecc8bff03d46d88387188e0e0c2b88db728da205c48b80f72d821c94531852f1b7903de2ff851f1e5a03d46d88387188e0e0c2b88db7015a2f845ad818d044e5b041b2818929a204947298f0507ba03dc7c645ff8bfe147c0358b5b07060e1c62383650ae236dc07a8db1058632a46739393019e20543fc89088bff2f8428f8b5b070603d46d88387188e06342b88db7044e5b041b2818907ba31547bc8e351dfa03de07580f68a3f0b341b2438786ca062453c8ca9070e36fcb9683b30e5209d46a38edd1d520e3439790750bd613bc33143878ae236dc53c83d916b608c4654836503120e1c09886331a8e0e542b88db701ea36c42ad87250a5e540488f43d980b623da1c3cbe10ae236dc07a8db10ab60d940c483a71d7a36f43e183871a8e47f43198aab15410e1e1b285711b6e03d46d883a716b61c940c9838724520f621c3c85b117e1ada1b2c5ff16b635bc0c485711b6e18ec30d81ef19520b5428f912b10c2214c2568da101ca19fc1b2866b1a8d0d9607a8db1070e1cac0c9836504f6358c9598d188cd74b641d880d90ed518ee2b88db701ea36c46df855b1ade32a41d091828c3717fc5ad85711b6e35bc3da80f51b62311cb60818d14ca03fa2ffcd6f0ae236dc07a85ff2d8232a46e891828bff016c53c88f68313161c6df85ff00e62f8430d8d6f0b12062230dc2cd0bff03d46d88589188e06342b88db716b6161c6df8ca918aa0eac4e545718a4e36f42b88c4724e235bc2948be10a2a) (ReplayFast.packedGroup 6 0xe849f3886511fe21ac32b83c1017a014c28a87a50d1203dc3928d7f0dea246a07bc04d065a016c07b8da681b702f40298527059a01cc5e78a491ae235ac1ec8ec7186502f60298089009a0b3403980db018e02f45e78c3315560efc30f40bd80a6036c063804d059a02249aa80ad0a4e0cb403993e710ca21a44038817017a2f8ca6c8c48817b0134196805301b6031c166808926aa4f9c430883928f214542bd8117194602f498f82c51a85045e026832d00a6036c06382cd01124d549f3886511fe1e9402d80f7a0f24b4a06dc57b00b6441491184df0a6502f6026805b09c201a2044d1af00a70134166832d00e60b44029927f2a9e08ac3d9967f10d222fc04484ab01b6293405e8c4101ee366c4be82711b3a2f0c94440f785a2036c52680bd18820134166954f065a016c28c840b1c7e25b42ac89e3099a55d49de91df05a20b34aa78a33073e0ed423c813a81b70b4402682cd2a9e27d419683d92aba3102044c2d100a628cc029804d065a0b44166954f00e649fc115967f10c2022406d80530112013416680bd08460b44525832d2a9e01cc93f822b2cfe21a440b89f5015a031405f80f7029e310c0c2842f036d03de16880bd14960b34aa7807324fe36a450e89191b71036e02d91df009a0b3405e842305a2292c1968069058a03742c78ce5128e0b2c13d93691a8902f6026805b018e163493c81a521d90226029804d065a0b44166954f00e649fc115967f10c620cc434885f12a60b44166954f149a0e846cf807324fe08ac4fa83d9149615146d78089015a0a8413d83bf260a351456382c519c902262b782d113ea0f6452582cd2a9e01cc93f9223090a11c41df8827213a139c39c405380b6014c456804d059a03a417e80891e2601a44a5826b203a1a342ff9051273a13bc84c408980b622b402682cd077e477c03482c501ba1d8407b848480a70134166832d00b601cc05680530376279c4ba8a71070644aca38886510d206fc4ce4053818e014c3d882cd011230cc06d855d017a35aa06dc04d059a01cc5e78c332c1a02b419685a3242e0592044c04d00a60cb40448e3f017b11a42ac83cd09be11fa044c04d065a014c1688e3f20ca014c026832d1c7e156406d805b01122a5403484ef278641d2044c2cd00e6283c29c8733076a068a029c0ad009a0b34196805b00e62f7c6b6947104562a443d98ca7188a108c4348861102e214c0298daf031a2fc40db4053891603a425d88971162329c166805b28e231146b6807317be08ac29d91d519ca07042ac91cd1a8a48ec154404d859a02f4026808900e60b44a45917b0956014c07d86d1226503ee19d857880a7013405e816300e62ef4029805b28e20ed408e863101f6094c1288255079225a207dc0fb022e1ba41f6411d80a6016ca3883b5077e013403980bd177a058cac9967704f2045c2dc84091d69045e02d90db2b320b1407d85c9217e3dca05ec089009a0b3408b852b0179045e4e183d9022e016c4e190db1c420b34029804d01120efc31680270a11045e02d89c321b60b3402994711c42270c37283bf076a1edc39082df1d56434c33b801a80a7014c0dd83d880a7054c08e8053009a0d6c03982cd0a5646cc02d81bb21b60c9ca679489080e058406280bf005e045c6214153823a014c166804d011218b40b186e5298a06ec31786230b3a134cad6411d859a013404480bd059a0134039852b177903ee06d88fc80a70b340268089023a054c0298639017b01cc16884da80a7054c37980bd0916016c02980fb1e25054e08e81530099047605e848b00b6014c78982cd009a04740b186f303da03ee80e844b0b3603ea0f6c04d059a058c37281bb04de0fb20b1c08902c5047605e80db0376016c08e863121b623f42e4826f28450476029804d0a560b4403982cd0b4a45ea07dc0e9097a185a05ec053059a013404480bd01f60474295862c823b016c789901d08960224166807305a21244a45917b2336268434682c51d1e016c7898073059a0224b0680ad099e3e3c0af91c1226503ee04482cd037601cc16882c504de01d407d8547291645ec25584b112563174a128459008a058207dc6e507d902f6166804d011207b2029c2cd24710136026805300b6477c16284f109d23e347588f5f201606c4231810680a7014c05e804d01f6047427787e8823b03cc039805b05a24be40448539008e0b348aa80bf029e310c1b583b481f702f4166805b01e6455469f40bd809a02f427884e90ba102f60dd804d059a13bc1ec873709ad014e203804d879e0b442b885c700b603cc16680fb058a09e4ac18f2501d204747889003271e01340299005084a016cb3b80bd0c12031405f8e1514520ed208ec63b00b603cc07d82c51e4a4ffc85d811d268a186c171463b80b603cc16680fb058a3c94168808907064ffc13d811d268a186caa78947073e031c974461b80b60b1413c958b138a554a2e3c2c5196e0f3c16885719eda03fa1e7c26f00ea17841e7805b20063c4483e8fce893f04947698f8c848b4cac936897c81ab0eb48618aa0811303542b88245058a03cc2e385252e2626dc24f80888b8f14942bd897b01aa09bc2938571059a016c03982d10b8e1e648bd80c71e820efc91c96b28b8f15ec4bd80d504de0b3412882e32db20f641df85a5a03a166e346901e8ae347442d28527235e))) (q (ReplayFast.packedGroup 6 0x17e026805e81b3013406c469380321a4a4e2c04d232d270e0268e4e82db01340b6460b8032182a4ddc04d232526ce00c909a934301347da4977803225da4cfc04d2a4d20260268808933b01347064473803211ca47ec01911f9089602682248a1f0134287499980323c9a4c7c0191fd50a5e00c829692f701347ab4975803228a24b8c04d2b7d00b6026802c92db013476f4965809a3b0a4b0c04d14dd257e02692ba92b700645204959809a57ea4a9c04d2211252e0268ec8928f00647764937809a3d52498c01921f911460268450925701347d3441d809a1072491c04d182522460268890923701345394909809a578230ec04d0c39240e026952c83ab01340ea46038032180a480c04d24d504b600c812c91f701345a248f98032518a47bc0191fe5238602695e8919f0134a9b46a9809a1aa2457c0192a9522b600c9046915700647604897803255ba447c04d2189221e00c8a9c90fb01344e6485f809a511a42dc04d1f6521360269464908b0134a52482d8032540a413c01920e920660269162902b01346434807809a4cc23fdc04d25951fa600c8eac8fbf013469347d58032491a3dcc01914b91e7e00c8f708f330134a21478b8032389a031c04d00c51dee02688448ee7013470c4755809a2a1a39bc04d126d1cae00c8964861301341844721809a257a382c04d16c1006e00c801a882f006420b4175803205d237ac04d15a1188600c86208de3006451e46eb809a5bfa374c04d2bdd1b5e02695248dab006451346c1809a539235dc04d2a3d1a6e02693348d130134a88467b809a51f233ac04d16c9198e026946a8cb300643cf4653809a4cca327c04d25c918ee026928c8c5b01348c8461b809a4c2230bc0190d8117e6026917e8b3b00642ce45d38032282a2e8c0191411173600c8a068197013406540e7809a039a16ac04d05a9092602682488b8f0134570459b809a2c5a046c04d011900be00c802e8b1f013458a457b809a2c3a2bcc04d159915ce0268b048ae301345894547809a2cf22a2c04d167514ee0268b028a6701345a04509809a2cd2273c04d15a5136e00c85d289af013458e44d3809a2ba2267c04d15fd13360268b24897b013458f44bb809a2cda248c04d16d511c60268b6888c7013458d442f809a2d9a216c04d15b110960268ae4884701345bf4413809a2d0a205c04d16bd10260268ad687db013459443d9809a2c1a1e7c04d16ad0f360268b18879301345ac43c1809a2dba1c4c04d16e10d6e0268b7c864f01345a642d1809a2cb2166c04d16550b160268b6c855301345864291809a2d7212ac04d1615094e0268ade84a3013456d4243809a2b8a0f6c04d166507060268b86837f013457641bb809a2be20dbc04d15d506960268aca82cb013457d4163809a2bda0b0c04d15dd054e0268b82829f01345974145809a2e1209dc04d164104760268ad4822f01345a340fd809a2d2a07cc04d169d03ce0268af281d3013457840dd809a2bf206dc04d1701031e0268b72818b01345a840c3809a2dea05fc04d16ed02260268b7480e7013456e4069809a2ce202dc04d16910066026801880a715cc2fc404d809a016c063947107b217d40d385cc809b013402d8069011201cc06182cd076a09ac05f805328362fbc1aa405380b60134034808901860b341df80dd076a1d84162841300e6014cb0686b9015a0cb43698709018a26649d489e1154e26cc55b40c5809a022406182cd00e6016c034870906aa09ac1df80dd017e082c98b80f3076a03145148a2b20ea1044026808901860b34039805b00d21c241aa86ef04d60efc06e80bf04164c5c3ca86d3058a294c3ac80532c1a0e0c35c80ad065a0b44327847908d610b406d80e901f23e2c9d4886510d2301c0df8c6c81f30134166807300b601a438483550dde014c19682d122660e246c18243264503a6026805b01121e5406182c5017e294c03482cd077e1d64327847908d601cc38483550dde014c19682d1095603a489983891aea518461a40e9809a0b34039805b00d21c241aa86ef0da6014cb0686b9065a4ea46e48c5314022fb206dc04d00b61e5406182c5017e294c03482cd077e1d64327846b08c201cc38483550dde1b4c029960d0d720cb416880db1f164ea44348cfb2cd2375206dc05b009a01a435c8053065a0b4489983891b02588ca2940bf858a016c02680690186022416683bf0eba037405f80c512d2310c1488253028a03e40a785c10b9239bc37840c381b60b3406140db93d60132061c04d00b6252c0348073058a09ac38a80fd09d611fc87a8355061603a406d80c281d3016c02680692472303406e91868187013402d894b01d23c4c80e8f8f006a030c7e840f981f2013207bd2391e25022607e913101ed014e8d782cd0a4a0efc04480532472036a07ec0fd0099014e168805301e903e604f8e29063a310a06dc05b017b3c4c225901c811303e40264053809a014c06d8089017a312c1668d7300e62f9402d811700d213cc413411780a6036c0448eca81ef22bc02640db93ba013205ec0bd00a6149c026832d01b6045cb3f886910be03dc53f8cab1b660f6432b83a10a8a312207bc04d065a036c08b967f10ca23fc43083c1017a014c28a87a501ee329465187250db21bacb82411780e608ac5c7897507b103de1d08657009a0cb49ab804d065a) (q (ReplayFast.packedGroup 6 0x3340648929015a0cb40d581590822023c030802f09162f1c08087a109be146c72a85eb10a204a401a844b024e1ff44429041101640ea094c131046a0b3c1db819b03c202b41968129018a3c644818a2907aa0624432855b11420b1490882cc90a304c47cf88511e123c140948749018921462258ab91f463f247e08c251f85202e81c940320691b8e098823503c20324767808f0dc51aa60988e0f2e1e2a8c80e86a91e250c5e615831705811aa6341844b05c5119635484b108c9124e24988f8861312dc5c94233861208ca3f2d00726d63f82119c233145621fa3eec1410d091f1e6ff8dfb10ba108a3d7c3e312711ea625b840a8f3f1e7c0a284a91bb51e7e25a84a70921073e27982ee82ef05dc1f081cf04911d4e7008d771bf51c4e3d586908de3339425b83cc8d8b03f4168833504a5029e053896c88cb12cc0dd43c5896e15741e74353879233946d78d4510b2329a126c24d08250c4648d8caa860b315c1b1418981b60e9c0c482cf01fa14bc3d483d50846219435f8310831314bc18280db074e108c35f87a3059e0622182c3050a5e108a182c30501b60e9c35f87a320fe0b3c07e83d510ca0c4647f834907890c16188830500ea0d4c297937d27fe38dc232827886a7037c4e543058622036c1d382cf01fa1ea41ea886311ea0d4c16780fd0d72036c3628163060a02242b7834926fe27da366c09320251b1607e86b901b60e9c5498235026202243a9855903c6066c1a489f686231ae406d83a706220b3c07e87a907aa14bc43288ff0692108c16780fd078b2a6c16843118a5e1ae406d83a708461e8c188818981fa0efc1ea818910ca1c4c16843118de2036c35c86830f4a195c18883c508464df4129833f0d8a0b0c36683ad02c6113c7638125270a02244f183c08d9b12f42a2828f2d191b1621180db0cae463407e43c581b60e9c1ad865706220f1421190410c1e14b41e443c5a6fa108c06d86b90c1a178c2729457067e0ccc129879f05a10c461ad831101b60d6c32b86b901fa14bc12991130e3e0f12188c0db0cae1e941d383110dca1b142a287270586284c29584ef097a0f2413e87dd088a419a188c3110a8a1b161d6816301b60e9c35c83c50e3e1cf449a80890dce14bc48b818d04a6205c96043c58d9a1b1434185970daa14ac3294311878a0b0c18843c58d96036a188c4bd04fa0b441e283830d721c9c167835b0f4a24d4334890d11ea233441c885313e20c44ac346f1859e0d6a35dd29b14b1150e2a1891687971e8c36c916b0795081e1038f8c8c2326ec4a5848486a339ac40a41838a5a060a19bd723295d060e09e8673080e060c3e3896706062264275858922cd060e33980210306021422a896104e629d4457885f0911060e19b89d1066e184423f83370c220b1c87a845f092a560c0d587c70c5219cc4b3830306a2008434184370192060c08086bb03a246f46488f131f1e407437891b3200209ac3b8c35506161cfe8418fd08de31a0c7db8f8507e62b240af826b27fd1aee75092b88c230c0c22690eb2e0611e43084337880e19cc4b3971f066e1aec3e386290d06122448893c32e462e4461b93d3077e48e419d8fb7295a40749ff826b1f0a2b2235dc68713450cde3e3867312ce0efc91c901a8607101c115c4ed005a12220f6c1ed01be0eb411c83b30706162490092b5238e4fe416184ff0d360784a478611051a53cc0fa83e304da01d41918d8b04561b3429383371c3611ac1819341090d0cde36286cd0b121bc439f934109c214fc24380191a5508ae5d7951b0d76195c5ff8e9110b2183c6b341ed875a08e41d98383069e531c9be916d1ede162450a81e0818b07b40e08383018a0cdc2128b6310ca08ac3d78942866f1f9448388a503da0cdc0e0852901b614b42058771087e484428d80c68fcb07b419b81c1070621ac3f280c510da2d8c06d852908491f9693880db0fca10941678a3102891f960e0880b10a207b409f87e51466207406e4a33875a0b64299433783820ce419b8425018a0b3c0a28a310a52036a518c52d0962102a517c2c3099928b67cc900b05f6406a515c22f02c5182e657860a882b53f420a4345976a2fe48688bca862b39ac33e8e1f0869006600c8344809b013418a4595809a165222bc04d08ad19ae026866a86c301341b041c3809a070a1fbc04d07ed28a6026907a929b01344a64429809a10a2472c04d11c914d60268534833f01340cf4a27809a2ea217ac04d05e904260268108918b013446245fb803217ea511c0191d45260e02689828a9f01342a745ab809a16aa50fc04d177101860268060943b0134771444f809a113a50cc0191c71285e026950e8b4f01342d3479b809a1e6a4ecc04d13b107be02681ee91db006447644ff809a13fa2bac04d0ae919960268664897f013425f46fd809a1bf20dac01903690b2602682c8842f013410b484b809a212a1bcc04d06f1283e0268bfc8eaf01343ab4a0b809a47fa4eac04d13a928260268f7c940f013496e4a01803242e24fbc04d2a292206026888093eb006481f49f3809a489a4f5c01920912226026888890ff013443f49e9809a55da465c04d1195279e0268a8c93c301348b249dd8032291a4e7c04d158927360268b9c8dcf013437349cb809a3b6a2abc04d0aad1a76026869c939301347964635803218d2376c04d0dd9) (ReplayFast.packedGroup 6 0x4a6031813d04e609ac08a802b0306079485783551e6249240a8840715ce18ac22f41158a5a00aa084c407005503de1df80f680c300ac203802b0a4a0182031c52b0055018678e8f15005604f422f8183058e0044030899f00c601ec3ce8f0a80c724eca7e80631129018609e95830056060c21b81e5058e00443418f0d0c8204540308f13215204244f0865d07220e2c46d8003197904568928723182101861df845f086e071c0eb81d1082a023c3908d0f1c3e53fa015c13d0d060b8c015971f0ce65c3408a80611c110456008868305c6112c222813d215e09cc0c4807c80c3018409e802b2e3e004434182e30896079408a81290bea11dc23489a31e3104a603080110d060b8c22582c70a9a1c8a08ac0610056004434182e30896079409e8629058e045409490f50b66121427a942c8253425c7894115805604f4314922100c22f1c3d086732e1a5c7c008868305c610fc225844503ca0e0c08a872311121624242846b02fa01f41358129037a2e9c64c857b0c4e354c65c8c83218e0dec20684da837b12cc51482c482fb0cb455285bf1089045603082c706c9018609e802b0ce65c34b8f80110d060b8c225844503ca18a4163972313a60454030847908fa011c4ac85b3110e083410280e302fa1e641db81bd286e0da42e0860309a25b320dec3b70f02270c03e812906a905f678981e30386425a08ac673149e0cda030c13d10d900ae008868305c610fc22581e5027a00ac3e2877b05ea05f408a80611d9e3d0423e84ef05e63cf2030c11500221a0c171844b00561f143bd817d03ca239478982c7077e030406481c703a20184717821c822b04f401587c50ef605f40f288e505ea143c3df8a070f42004434182e308960b1c39189ff21ea5c4c24286b30ab20cb41ea886510c623fc47a959080571a0c171813d0d2e19c408a879b037a1fb401541bd84e6195208ac67100221a0c171843f089605f408a93ab295a3c5c21895f700ca0d4208ac13d02fa19bc008868305c6112c08a89fe82fb09cc0be41158ce2523421886190e45004609e8011022a060c167900d037a1954045852b01f71b5ca4584ad01f61b445e841bd827a045475c8115002200c60c18030822b004409e868305c60454b8f8673059e5c34857900d0312382427784f10367410c17f8f9a83131a0c17186af02fa09b44a691f512c50456008811507b61aca08ad71304da1a0c171802b827a27fa008c13d005606f423c9035027a00ac0de82cf04e609ac0f582c71e362aac81d904108f2011c0f28f9b006a004480e874f022a08041068773033648dc2d991f3214e042208acf9b207640740d990410e9e18a423c8047144e079408a82050b66062485389f3246a0cd20c4c1092162041a08ac1e5246e078c411810713e642ca008cfd900a2092c82083ef008e079436081891fde0efc04c80c103a21014047802f02020044446936b08ce122c29e8721022a40e2202d48709190626857804713e6027cad786072e1a24c41aa840703110cd620388e4837b04f47b48335027a06f219ac13d03d641040158683058e121487a83351fde23043f988e3270e087e2778d1e83d713a4015c13d005641020f0c08f005d06f61398f1a80570784555802b0eae04f4699813d0d064c0c82b863d043e3fba015c757027a07840f2868304d609cc16782c71e3600dc0de93c12a460efc81d80c1080a21bc4428611286e07ac32093e52086138481c931f138e40d423a8e09030600aa308c6830c7a19bc39d871127ca410a0dec75703c204f41398f1b006e0b1c341901d214e50dc31e81bd20763824384802a837b1d3c0de41e1827a09ac13995830c2221fc22f8f1b03c23f6243fc13d04e621b63418e0905c51d5e09e90288e231c449be4607aaf2181c9fa4611827a3da21ebc1a324710cd609e8d8a83c304f42268a5f205103d60c5896f07ad013607a8595066a0132097c383025e348a0d8c0a500c104be11d9319235a3e940f1407d80fa400a06fc0ff0eae328425783d880fb3c4480780df04ee4034346845b008609dc171847908ee443c02e84510c2a04bc0f08f8d1ebe01f423281b1201504be294845081bf13a422d827701be04bc2288610825f146c29480df08b609dc505812f26b21846806868d221e03d206fc45b01be17d430894ae8c8b19fc072825f1ac643a435e86eb0c8a02ac8fc923110d618c4158486b89b60b7c47b485d837e30e425984ad096e30cc61a81831875214636587b71e9d188636587b70ec61884772482d8292475a405c7ad1df518d690786348ffb3054aa8470989d22262313c3410c4d169e0bf85a68b7309dc9a041fd845e07f2239c5b908e5185602e8a1c889f056422743a38746185234ac7090d291b8e8a3836287870f0c4de46a9827a273a165c3930595137e7878f108997227426544738b9227d2166c13108e508d6106899883c304c44ad4181886e06241668529030211e432990e9183906060c08589059a13bc13a8131046a07840cd81972abe0d2417242cd84ea060470442c5a25a12cc87341898b1204a609e852917460b3c094838313de2642094c131059e1a0c11a86a90a5e0edc0cd81e105c60b1c52786e309de11e40948f432e06281c35f82f4825304c416786a9076e08d40cd81e10d060b8c16386e308f2472c4168a4f0a5e13bc97a83491cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x3041df480d9e861d247a247b98b6e09d475c476f8ba239aa2dbc76f005a16dc16a9307054a101c22f85e10c1a18e413787b91e221f4429285170c3a1cfc46687a10c36195ca7c96570db21d248c186368fa3413c842906d21111ee6203845f0c720b54983852501f516de203811985aa4c1c22f86310c4a161c23f80a10a2e13ec08c87b908de16da3d4c68f096e1b6c98080c287bf43ec9fa87c907bd1b6e0dd865701b915f65cc86570ac5159ea9e8e7a881701bc32b82e286bb04943d9857c85b30a9416a406f80de2f943d485291b7501be03787a91b760cfc2938dc0827f441c2bf863280df1ea46dd840b05c61f44067806f1ae60b646da813f1a96064c1ae915707062164656435d881608a41a1834f1a3a42346e0413f85b236d43e8806f1ae6102c06782e30cd20f1c114835d06860d3c68e8dc1193e1b6c09f8943107a232440691510e3e063413d88eb18950d7616c8db50fa201bc6b987a91b761f2420580cf078e08a45508c4b024a063428a921d028236b216cc7d100de35cc3d48dbb0f920b646a5835d1542312c09285671d2a3e321aec40b04521ea46dd82e306860d3c68e8dc1193e250c41e91510ace09ec79742d98fa201bc6b9840b019e0b8c33483c7045220bc1a1834f1a3a370464f86db05b2250c777883d06ba2322417c3570f5236ec3e491570ada0ef2037c7a91b76149c17187d108161ea46dd8a851502370403788c28fa3102c11487a91b760b8c67589231ae61ecc4178865031243a4983867f01ca11a4208892b1b82189c4a18dad1a3a13540aa86ef1ac604ac10e85a90fa124ae3d485271b751ea63d482e292470b0c6754911922212cc25a82ce8e3701d438d8362923703fc289c513099d24460a286678962036a2fec6670bf9242625a84b10845241e1b08c44809b3c6c3468f1c8023004402640df8022037a3a9c0110ea51f1e00887c6849b00441264645802219122cac0110b290d860088360885300442144535802214d247dc0111301231600888c48aab00442aa48f78022260a2a7c0110a9d16ae00885aa91cb004450f48e3802228fa2bac0110ae919960088664897f004425f46fd80221bf2164c0110591212e008884a86f300441bc48498022212207fc01101fd23860088a0a91bb00444ea48cd80222822465c011178122060088880918300448bd48af8022417a452c0111195227600889e6913300445e243df80220f7a1f3c01107cd223e0088a88911b004460e48898022273234ec0110d3921fe00889b890fb004450d486d80223b5a404c01110112116008899c908300444bd4823802225c23fec0111bed1fee00889528fdb004449b47df802224aa20ec01108391f2e00889228f8b004448447bf80223bca043c011010d170e00885c28f43004447d479f80221ff23cdc01111c11e660088d5088cb00442324781802242aa3bdc01110f91dc600891a88eaf00446cb473f80221fea39dc0110fbd1c460088f228e13004455f470580222ad2375c0110e091b7600886ea8da30044b114675802219d2331c0110cc5194e00886528c9f0044327462d802218b230dc0110c350b5600882d48d6700443e545c78022171a2a3c0110a8d1abe0088c308d2f00445e646838022356a339c011176d19c60088d788cdf00446ec465d8022374a32ac01117d510be008842e8c7b0044603463780223792315c01118cd18a60088dee8c3300446004611802233ca303c0111b8d0e26008838886b700441ad432780220c9a0ddc011037517060088d948b7f00446c745b380222fd22b1c011172915360088d888a7b004467f41538022054a0a7c011029d051600881448277004409d450f8022336a282c0111bd513d60088d5c89a3004467c44678022308a21fc01118a110c60088bfa880b004466943ef802237d21edc01115650f5e0088aae872300446fd438b80222f521bdc0111b050d960088c5a866f00446374335802231b217ac01118110bce0088dec859f00446fe42c780223592162c0111a0107ae0088e00817f004405f41e7802231820f2c0111bbd06f60088cf68313004444780110f3d060e00888ff11421b74a8485051bd505f611d92a482a300442038428827b1744191412989e2045631b900a82130afc9fe40e7a3ce411205dc6ef0fa24922052c4f3211d018e1c183d680c30c6c3e840318cf23bfa015c0a501cd0046167802b03060794031801100621954527826d0116116c42b94af08aa028429583bf247203ec82c403180c604f401581830d6604244204011805610dc16380110d0600c4030826d08b6115408a81290be2330c8158fd311ba02ec2b14129a04600443418cc30be63f5208ac02b0062018422a8f65027a00ac018806108b6560c21b80110d064e84015803100c2116c21b88d710ee04f4ac1848909da00e42018f62806304f4015806b1d72018c018802a80c7018c094817c80c7018c08a818904e60184135802b086e004434185ff0ee104a60318115031204f4139806104d600ac0f282c706aa0c2c0de8151025106f621b80110d0617fc39f4189805614ac0c441b187060d5491c89ef1922425c11d837d233230aa0c4c02b211604f40f2802b070618a4163870909e648e484b937d286e079a0a8c183076e0efc0e8835502a23ae40d88eb282fb07941df89d100550546a918e451d71) (q (ReplayFast.packedGroup 6 0x117421b9029205e40340018f692d165274437887910f6435c3f9826d1fb2052c88e940b12e60b0c27e84af052a0c2c87a8091020202e4918816707c23732048c45d08aa116c814968b00063da4139900d205e022c1368fd900aa092c21b949d13f621bc048814b1fde0b0c87a400384e611748068455205e116c814807f086e000c1368fd9030648c4a5781ab041211ecac190412076195c1fe886f10ea21ec458940b09561592104cfd9205e0a5481a888314da123418682a5057e3fec37681132449060e050809f2145000e22a800329421494375400388ba4104139845d201a1154817845b205201fc042808b086e177c1368fd900060ff4437887b0296502c98c848b0dd5000ea5790290412160c00182bf0dd5000e001901c829710dc0a54003a08212347f790350c8211ec81d874f0cc2243c46d80031a66437c1418c4d06b1052e43d90d700aa17dca05825d091612ac257830b0cca14c436240f19faa3f6c73d8fd8819b3eec81540bf937e184a044c01303a202840648e6b0ba24a5c09c80e308f214b40eb81dd09c21494044923108aa12840a5966304e6560c21b88e51f1a400c80291a110e21b0ca1a900c81130abc28b937d07061ae421b845f0822022405f825704d60b0c30e8bbd0d86403434680ff11f6060c80584d910ca0a2c3ab40bfa8261a241aa85dc81134d7c3fd401381c611e40e381d1233e145c009845f011e249a009c213019a038c23c852d03ae07740e3919f0192138428b852526fa028400984551202052c0c482af260e125c044934d22ee0eb43598dc481130b5c91885170d7202b416e83b7068609b451c86d3076e0f44035820f0706085405f8089096e08b407884cd09ae195c16d40f1845a0f1c33480f10a66164c03440f18cd209f4156883d107623fc42a82e11e0e561c6fc4089870603c439b8089097a151432b94d681e308a407887f70fea23fc41c82e119f64a9c6af42e1867e436205fc0bf07220d6c31b8711067e08a487940bf845a0b84078814502a602fc2ad8ebc85c308b43b887f70ff223fc45e85a30ea60cfc37f421585c2085430c82f508621a5c89a867285c3094c37e84250ab601ca10ac4b70689083e07f864f1eda0cfc68685788313224423a931f05860eda071c0e307663aa40718a9f07665cb411c84eb0cda32bc4e8847901922aac06b930f11f1038e0c484eb01c5062610a858d13a211e410782770bd20622107c48124ae16344e89473230a0324050821505aa0b8413a826f2bca083c4ed812905cd0b8624092571d5216344e881d708f208540e881c705aa117c047831520e60b82071c585042a13cc4e880d90d9601d423c8741086e237426c82730d9e038a26ccf8d20061b0c806803d220512062c6866b22d9085616a867f10fa113493c81cf842a18c426c80d909024b643ac916d0f8a073a26cc4790bd1085616a867f10fa107c2e9848108a60852240c2d50cfe21f420f96f70d96036496c916d0f8a44f40e7875d09023a320e7c0d9039d085616a80e50392080c33f887d083e174c05082151cea48c426c83170c891366101820b01ca19fc74f8e510562495a10ac2d50cfe21f420f88ed0f0a03940e485d30142008406485d10b9a085447e447d8c8e0b52170cea907660b5423d918504260adc1958eaf041f083c1b1418981420b54139826d010a01fca5792310cd645b409480070582084c0c4820f230a5794173836283130364097c02d09c2288a094c5c909b211d2071c6c7008e01d422f847f05aa001c050851709c21e7454582c1041a0384877940481034c1c16a404781c6101c23c808105aa43a406f81291f12062402386c1070613bc23e80ad025e155419682730b4a0efc8e9823b0a521e0c3c385e504f60acc69082e105c6165420588c5237e2a422f2c26b05aa276c73883b68b4b1c643e08e4a8aab04a4293812f01c6101c23c808105aa43a406f81291f120624277847d0a52272413c971310460b84332840b201d04be071840708f2020416a90e902523e240c4804709de1794293827504de20bc294869d1a2a1afc3ea86652021038e2778765010211e4071812e893b1d3c3a69044825f13c40948f89080e11f4277905d01021a7424e82e30b4a04bc06f449d83121afc7cf8f350cf2112c821449ba3a642c416a826b14410b864068f408253020420384790ca6038e87482d48103101c23e93190ca6020423c90e9008e13bc4048555018208e424e83dd07c60eb40eb812906c624847dc849b0f2a13bc1b1865307f6103436a82e11d3e038c24c86010a5e16e421489150882102c3b9c0e7201d1106440844106624012300c5c300d601f4073840b1102244419986570ea5126e2aa849d075a075c1ee8047080e13bc23e931906c604a41f186c1047211e432988090102126c44786b1011e3adc38e89a1134a2454214860108964034820815f1f3e1d2448846018816153c3ba900e893b155411c8479080e11f498c8653008e13bc24e86011056494c44346018472194c3c38601093251bca788aab0686264c4f2455588f2101c23e93190ca643a44048081008e217c40a895913e61dcc8af8887115655c43ca87870f1e14342aa8929097e0f843b648c388ca0eac488408189de11f4040947307665c8c4ac449d88f211f424d94a1260e12743c3895905aa383c555946e905f) (ReplayFast.packedGroup 6 0xdfc100820b0286216c0daca2d13462e44631833f27fd06969be943683430d0cb13937d058652ca0ccc0ff0c3e252209fc2a90b1e3b1c2b8411d815a03fc0398199174e047401e87ab175a04fc08381a107061afc89d863f174906860cc8ba7007a2eb407f811d0f5601cc8ab834305a60ea435f913b1749066603984b701fd05461ee94ac825349c43bd8151058604a20a8d27113a210a2094d271030601cc68680c124e216240c181970252054423f4197896e01ca094c239025249c40c18bb517f206640cb8428833301cc1c183ad10b22f2a0cbd10d0b1208e492988f9092648c43c38eb904ea51ba0c1c0ff030618640cc84310342158c2c4877b085205444e8847f25fa038c17a855b034a08e40cb83dd15560a0410841a5834a060c30c8199086203fc0d08563085216240a8847f01c60bd42ad8e3f071506960c184290ef60cb40cb82d50c8a14ac3844197830618640cc843101fe06842b184290b12054423f80e305ea156c392877b08c227448868239032e069492983ad0d2e14ac8fd863d114e243453141a5847223e42498787036a2a842958898832f08e40cb86c12bae23e20d0c61900e602d40a881a105ea1e9c1d59300834301cc05a89ed071615742c383a50e525ceca36869708c238ca0ccc1830c32066416a8073095a475432a4199830606640d0885f034a265c1578469081a103c44b41a583061dea0d0c0c1047204a43bd41998ade060c242848908d221020c1c18328f201cc32a852509520b8a0c1c03d05ea03fc03984310306158c293863d1d060e2c28a964d0b65060e01e82f500e602d49559271071504765d38527175501ce0d0811d030601cc0cc81a503e2109410283132556118405691f70851081629381a1040a10940f8c03d04a6068408e81f1033206940c18073031a15e493d80ad02a2498a102c243023a06640c18073034a0e8c8f441f1830601cc0cc81a50aba157c129803d084906862bc9271085206640d2818300e6094c2ae81d503421094203858727765cec39480ad08c2139c8fd9209236906860cc81a5030601cc2e383ab0a860d9a0c1c5c7034251e40c1842c83431dec3438428833b00f4968877a8333066429581a0833306740d0819900e61a1c3bd41998486081c12886d9033a066421286bf04a6171c392855b040a245c45f96bd0af207c41d38590840f145c0d04205833a094c0cc84250ab61c941218a630af106660ce8253048606842e387b10332162c102811d0c3a4e9c43288ff040e094496986b90ef605447548489039e295a103c199033a090c102861d023a4e9c43088530b1619ac2738385235601cc89382d70dea440492d82d4840b162c33584e707665cb475480d906861bd42bc838d1fed0686214819d9d0600f421285c7023a0e7429382430dae1afc9f3886511fe149438084088307129c292840882cf1b2c4bb414b83460ecc08341238006048a094d2210f1e15dc0ce91f108d2487c0d082350cb2128a088c58b0cd504260018f1081e3101c3de973b24c6161c05087630e5a18ec42f8de2817f1634071922e8173328c63a83d9194a2e840a083c7019e08a43424077a772014403b40918f2a0ad4ade40859dee3f6a03fcf0d1f963fbc77b8fe480ab1b1c3658027241e25a4106867d183100f63dd95731f1216048d68203040a00f424480550a2a14947c48581091211fc050803d235a08043dd84e10eb255d403f896b1f0211ac413407f8f7600f47c4858108fe46b410084e12aea1b1c36780270b0a55cc4d993fd12d101561c38762807b145429285811f1255cc3dd847f091215ac3b4924d0142291416a930723c61b7201dcd11179234d201cc36312ba4f2a004c9750701000e139845508b6117421b800301fe09b4ac18009205240bc8068fd90bee015401c8183246252bc08081ab07fa00b44378f9b21ae266c1f94039a052560c7b484831b16527401d90f48013116c01c9131000609b403f808504e6115422d845d086e00f4aef84ed001100f6ac1806b014205d4a5780b900fa40ac81180bf137e3f4c15d88d100aa0c3443d90d71ff210649ea811309160a9416a8239141d00e6001826d08aa116c22e8437045600e4048800908f6042401e80b98bb63ef460f403da056408c816902711aa3f92004d5830012408c05f8fd302224092004c009234221c401e87d3261603c2004cf9d1f0e3e4c7ca800900f5024621b845b08aa09cc001826d08ba17a403f822b0072560c048856f2bbd024603580a108f605d4234846f295e04a426d85eb2096184c2b6878b11ae186c43b8207234201f437c902c807303fc01c848309123f9c2b78108800b40c481191751ec9000e001845508b6117421b868d000a560caef80cd206240dc276826d1f3a3f6c1f891a0800b09cc22e80051ed900ee152939a800b09b4001868d00fe0214045845508b6117421b80cd2d1640c47ed80051ed602840ba94af1c0e052c161823910f6435ca05829f09163ff40898a0e800b1154001868d206209b47ed805508ba116c04580cd07d6001401d89fd10de052c5f382c321ea3fc2002c26d00061a34045845508b6117421b8005001a0404918809105aa0a9406689fd10de435ca428fda812311b434680cd1fb640c42f889fd214a21bc43d90d7083625cc27e830b06723734123877a8007022c139845508b6))) (q (ReplayFast.packedGroup 6 0x3c941ff88710fa640347348fe1201e3db432093af285e147484085ed0bde1e8c3a18dce81131aac03380090bcd019e0138823077e074494b402b80ce0adc24a802a80930cb400940258022275c012826d0e460a6c024826f1b16022451d808f09120bfc2758956811f1824033844d1e95022622593790be21f9c3f587ef10f22364a5193af1c0a3fc47b58477099228d2024c9d700220094196826d248a01cc0c1842704de362c3468f6a802309bc136808f13ae0044016804905720282024c9d7002211b4016909d00920f842cc83e3094202242ea84f70b690286245878109e23bc2047c9d7002200b46c580250916125451d826d0e464edc43d886f11a2528c7e38e0509f2255a024c9d7002211b4016909d0fbe04b4024810f021a25a2024c01108da275c016909d0fbe0b5409693070baa0124a1d40118606194c93887df13ae0c0c00880a1008a04b4065401184da09bc4119713004a110c72680110a6a2312044c025065a427455681b8804b09acb50401788d2194a009c0b90472002404493f9269a39d408980130f8626b415b8511108a099c2398416802702e4b96919f26fa022411c803900124fe473a81dd004a005c9a684e100ea071c1c180471d06295c009914d1d9e481403782e3059a0b0c0c491f106a612dc1e683d90a121bdc14840898072077498c802d007202e408a86c32e5a467c2708075038e08e402380891012194c0648a570816180c767821d09961292044c0b92e5a467c01c8075038e08e402380030a2e427c04784350112295a08ad72d005a149c383852f0a561b0c06480c1243604a440483311102102a05cc03903ba011c01680092a160d8a04ccd17096e0fb2043c53d058a143c3bf8404807308e401680092b36042c2759252806b102c6568ca507b20b8c3ff81068033000c153400980720eb442f80352b6e00243e18143102a066400c820b06e60dac1618e210b3e1c6c13c4019807200d40cc83ad075e050c004885f2b6e021c29380190132277431c862f0e3602e416f86d50ca502e601c83ad10be050c00483af006a56dc04381990032026413783e1122a1c6c31c89470a4e1f0c0f48519232a398440484290882102c073864281331f0c4c28e0b2ac6296c1c0401980ea00e402383ad10be00d4adb80090a4e050c1d78383015a177416180190e7a0db4361852b0a32144479b83f9081602e408340198072050c03a83e1058617741d683af0012217c01a95b7010e20541c08597164600643904087932a215c04f86e30bba0af42cb40358a5e00260168143006a021c506823f00720eb44d28009102a0d8c76a82c30a5a170a043c03500720eb404582a6806b00e40cc800900720ebc1d68035010e039c0a18915058602642d58687022a268c09f87fc822b0ebc1d681a1023a057408a41a1827e060c0ae81a08133149401a40878286002401c80471f1a400c20a8363075a0ebc3718035086e20541c180ad0bc2100c437887521be2214458900f20223f84043864108f64c6480585ab0e9242042348a370f52159409281a4810f3f841b5843706ae401c3f290e10132122c14282a507c20f8c3768721010e2c8ca9d9593086a517a0d0c183067e07ac19a81530a7a1bec1f74115875a0e0c0568107023a482c19f864e806b00e41d7800902860eb442f836306d649c429c85ab13c612fc1f0811508f613742a484a50a16087424c87ae8013050c01c83ad102a217c004836b0c92589c2f182c3006a068413c831f06420f843d78721043a49c424c8a96834300e41d68009006a066209fc657036900d642f9627047e14b415395b8801300e41d7919f02860eb440a885f001208fc294852d0a3622bc60d8653115a4c1c11e400980720ebc9be8143075a20540d082c3220250dc768813f1f1a01d40048279006a041c092811c806b1b0c7888075201a3e3401a86570386069424f81f10db500d601a86b90306127c36d8337066a0d9403887a328a6011c6e59002827f00e41d7937d058650dc768814322021b0c35c83ad070602b4100813f0cae060c19f833502a614f41f7850504420f1c067855f0fb904fe1d783ad070602b407f8107023a1e9409f833f22763302100c039075e4df4161943702861b0c1d6881503d6080408e833f199d080676882c3036a01d400481c304f107ae0c1833f03d5070e03a8525008e26dc79b806e836b069419f8c710f8e12dc0e041a5834a15f2004c26d007e0c943c68008834300e41d7919f075a2054161826900ea1fec0ccc0031391050e1ee8039828600e455580d58b1218ca01cc1430586066c550878306fe50dc2e4878501aa242c7628039219618cc275959a8073027ca4482dd26fa070c62e8038828700b4161819910be566c0a187c307d2080410185cf2c4e26b413381a12b5e172c2cb41a1ab3648fc20b41438332455c161959b1d8a050c3c1873d0b960fa411f959b09d606d20ccc2c324e20d0c169834d10be56dc1a78ec50332068403981830612069603984b7180a4f845fc41a1865a113c7d681a102c603740b286e7074e50720d0cfad03421c440f883a7034a55543fe41f198d612dc19b41a5889e0e9c35f8ebd0c56309c97889431225068663484b7066906667628107023a066422b414390be3b140a181a122ad050e42f8ec503420b0c76281a5102a0fdc27592071d8a) (q (ReplayFast.packedGroup 6 0xacc00e8083258603143c28a0306a207dc4a240c585aa0ad401e808325860f7c798408d811e0b5403382b3056a0074283850d0a161454046920f0ebe13ec79881c527e1023616a82b5001a0f9c55d4083807a0a1c08984388103195c42480710381007603e800d011e09e421e82d51a2a007403e808f000202047888e471112195c02084b5007a0312040c08f11390076006953b026e325400e93bf04c901f60478001001a01ac1398277023a023404180670c5a04fc1dd8369010243dc44e8b8d00f904fe09e800080cf023c16a800d00cd04f601e80408107023c041811d05aa0004006862d00821b740729413048239e2046c001027e0474046804313925612046c69b04ee023c139806b00020034046805d02ae04f40aecbbd1cda01f20abc08d023a2724047827302ba055c1b48bbd2d41055e02e808f001a055a0aec08d00b2047404782d5119e262402e8273001a0ca43ca82c106d2055e3e5862c823b04740a1c001027f14a4020411d811e0b5408e8ddd00ba04ce983862c823b023c1398e37023a09845de909d024608ec0529635025642f208ec08f04e6047409982172b3613ac7444133811e0b5484e82b304e638dc00681fb187a0cbc6148f010256319208ecc15074a30f2058c4ed0161045616183dd07ca043c752909c821f011c704408f800249c4020c909072212cc0a9400185c6000401e806f0082023c29387c9021e2a846a482c319d244e40b4410f8002149c148803d00de0b8c62493e1095e36cca3c8da2811f000401e840b001a0b54047810f022a03948749307203e1b74236805d26aa1d548b84115821e000401e806f08160b8c80f83a1082612bc6b4410f80020e0c087803d0f820efa087c08f05aa000401e840b05c600341488d7103fa232c25788631b4620cca09827b054202b41888583260e14a42288488811f0104000803d08160b8c047810f0706149c1488d7103fa232c25788631b4620fc78880ed1066255423e411384760eea087c001007a102c80f8001007a5b5a047c00d04f20106000803d081601041398f1c8083010404783dd000200f4037809d88160e9c80f408f8522000401e806f08160b8c6b881fd0742232c25788631b4620cc3e2827b01da0a82020c527000300342a7800103de102c020808f04ea09cc78e8fdb2082027438a8d1e811f153c00081ef0816023c03a877303de0104098840b201e188c317800d2db22efc80f8a610e0a0edc9fa82130d5221aa047c54f00020104006827905aa07bc205800d2db2023c361901f27ea039a047c00d02da155c09889ad09fe2efc71b40418f860d3c550890b058608e40f7840b001a14bc00f85dd0ee6075c020810d2bce418c146815712810106485834f03de102c00687c3154214bc00f85dd0ee6076c0eb82c304724abc0878c5712423f7c422830b2a761b94a4488b51d26122c11b401f89fe233c3b993f90d850006000808f00323212000c08f04e609dc2a782e30032000400f83632b364fc404d868d1b15007e16a801914fa382c006861512ca13b4020817902da138c1fa801f049226b44ed869909e204cc2f48551090d000604782730a9e09dc00c80010816026a065c52f119d026e10b877280031f0c161898514fa068c53480010d620432047c08f013601d413a80cb0b0e102a000c84b0002194a086c1b92d41032e27687728137023c2a7800d04f20d3c16a806301360efc3b080cb09da55ac9f880e7a826194a065c54f00c6026c171868d077e1d8461f80a1013a3c72050c00d1fb5027616a82a50be650e2047c54f001a023c13c834f00c6026c42883be8137068c205901e811f183403a827512ee102c04786a126aa428416483f8811f0b8c1c183bf05861bc433482c900de102c17183f9131636bc25b83ce8113156447b407984fa0a84165883080cf504c316405f85fe0a6a008d27105a9003600685f50022011c0068a8e802309ac0088025805a566a008c26d04de09ac00887df0fda00940eb8e6b06c6044c027c0c9018200ba012c011004a012601e83be804b011c136826f00220b5400690e908390046137826b058600b400483630022084c02f809b004a099c0248677017225642f489b10a820ef2024c26b017209ac016836307c6217c556402580124dda008c26b005a0d8c1f083e300120b0c008821d063e0c3c49e401184d600b41b183e11cea002404e81c7035215bc0e3809d12b211fc006c26d004a11e4008800d1f22009423c800d011e09bc815847920521a3423c8e091e2a0b8c0af802b8a5a060a006c08f004a11e413795830022105423d910b10e21f4c449800d0e6a3e640158f9b08f21a34a1782e30a3a145c29687412aa6060c292848b08d20d043fe84b900921d5a015c9d70022009414c88710fa6023c23c826f2b0609ac20a8fc91e124db47df80e70d8600ac044400d804a11e413795830022105488588791002023c23d80ad1c12019c78e903d1d2e057c17d8079104a0a8c07780eb001a013c41b8127035a07fa033c02508f209bcac1808f014211e47048011082a442c43c87eb1002275c78d90a702be4de41788825205e3fec006802b024e06cc0d58067004e00241de40a1804a11e4137808f1c12560c0088415221621c43e9868d285e0b8c296833f0305023e012847904de09ac008841508f6275c78890032016) (ReplayFast.packedGroup 6 0x496c2748369278e1aec92a4065870600741a483b1090255f468b8d45256636ba02cc2b505660004379800d06aa14e437780671912496c90789d913be261a02bc6050d3d00960128159002a0acc1528001058601144a8817302fe05ec0958fed00ae060405e860f0f3d015e0068057008e105402c8f1300ee3f4202cc4c5071a0e643cb8d3680af003415590b500ee1d42022c015007d00d60528ea8804b0b0c0128fb1002a0aac159803f056a0004379800d006a14e402286b306aa322405d81a713b101160128a25153100d601e82a5008a32442ff8035277220a443b94150d99011600086f306aa0c2c01e82b505660034144805700b20c5c195820b2c6a3e84022405780021bcc1aa830b007a1e340d88045806a3bdc3664035801a3f42012c015007e0cb400086f31556011c16180250512011402b803d006a1b4c3c6831b06fa06c44f28fed03363c4c7c786b9044a404c9d48449242d00d61598015007e0b0c012804500ae00f40238aab015a0ad400086f3001a016418b89e51c3a0cac35c84eb233e082ca78817d06fa3cdc7d08225006a1c7c171806f157a3ba202cc03d040616a4798912100c1015e15a82b300021bcc006853924b63224377837713b214fc0e9866b11c501161618015007e4d0c0004043a18e194a012c0010de6005401f82c306aa0b0c02382b3002a00fc00086f3001a009401e853924b632240aa89d901b20722012cc91203e407478990130892102a00ac273002a00942ab817905860112012c2b3004a067c00a827305de0dd463282c3008a4584021404580021bcc71b8fb12336183c4604043802a09ccacd8065008613ac98393fd09c21ce2021c4ef151d009600a806504e60acc8b682930b92010c177802518ca233c17540438aae41aa012c01504e604ac177401580ca0acc00a8025008645b414985c902e209cc00086f31392233c09182ed0b8a0d8c79d895e8087009400a8065258609cc03582b50566000437983ad03360da41d88c650d66048c27f89af0d8605742054025802a0194139852904762724467802503360da427f88a90e55009600a8529119e272411d806522da009430b881a804b14a44e481cb0909005613982b505660b0c1df93f11cb2085c1da803d06c63194144920f0d9e0a5a000c0010a4e0052000c0010a5e005200dd45b2005000600a8045004a010c4f5801b000211f433a404380360b54000867f0ce9009600d804504ee010c13a80150c5e0b5401287230e2e1c2c15a88f30c6a4cba022c01b05aa009400a800d00ae011413c869b00b20ad496180710b2e0d8a038c01b004a00549fa81ef27e1016600d82d500020034a098674808b006c00080450f8a19d202bc043004a00540068ed309fe1c8c13c87190e1a05dc1a58519129d011600a801b004a0b5415a8045265e3922022c0150036009416a82b50d2a1edc0f78f4f0eb63922021c06b00360b54012800d0ca6504c33f86dd06e2005400680431c9209e2021c65f0029010606d865706b5006e02280430082006c016800104ee3c82022c001003600b40208043008a381401283dd002a1f0c38e816f1b1657b421d404580ea05bc30a8c8e8087006c2798015004a0f7402187c30e3a1b7c37080410bd246040008a7d071e5b3476740438082006c0168025002a1f0c3858e29015613b4243404189e2006e01283e107ba00543e1801b060a010c020401b8086006c01283dd002a0004023852f0a4e49142ba4043804a0f8400a801b0a5e0f743e18001001a09dc02185b9142e11444e4869b0fae1b7c02c80570d320b0c72b89a9191e0d8a00dc071008a006c01280150f861c1c0328e2880e3011400a801b019601d40128001155201764e489bb1431011600d804180ea00941ee803f801a09e200dc02507ba005400683630036082c4d695f88037005401f802507c21f0c1ee836318ae003400085270cea504c13b801b0d6a146427d8e811422002405c8788803700941f080150f8600fc1ee836318ae000400682770c46006c743821d001253c4508401b8036084c4d682e905ce27a433b89dc807f00941f083dd002a1f0c0008e0b071e1c744c286df06c626a47308ece804b00540008041004a155c01f827305de566c03a80191376011c387870727023b3c02282d500ba04dc2918ddc804b0104006802480830054000909d00e20aac22580411f6101c684e8015000209cc0328041274a01c430a84f11d9d01c6177959b0c96165a032c0a3014d011600687d70435009602285dd004901160238a6b0001010603a86a104ea1c5c16a90bd056a1fc4349403b856600ec2fc401d85aa0acc72c8950802b050c0478001002a04fc00e804100e203e41d081c080832f5c1d08c0a803b000400a8889027e020400e901e802b000409e808f00fa007416a862d0cfe03947898b0100823c4400a88490676170432b8d98807707344e080650f2100567888f1305aa003415585dd002a566c0ec89c1008a3d1c2e8849d0075010600e807d011e18b40208f1316020aac16a800d28262aac874864d0935007604782d5003a04ca033c2d51026496a020c04100010076000801d00ce14540204067808e023c29c803d09e2251200ec08f05aa019c159801d04ea01f4000808d0a7200f404194f1077e0edc8cf93f51cce0a1c2fd40838a7200f404782d500ce)))) (q (q (ReplayFast.packedGroup 6 0x145c00d85c106f60b5400a84070f421eb40ac861d05aa005400694130d4e43a48ea854d0fb222ec2d1897d10ba038c3ab401b80420b5400a800d00ce01148958e3f10ca21a42568407114222fc00d941301ca43a4983864d0d7a10448ea805f005a016c0a08dc30a021d4c26188270a81016e0f2855d0d6e0d9407182f2808b0564020c32d005e0b52010c2d5002a00841ad83270f6a14ac0a996f50682219445088ff0a2e054c001838926565c14012c4072641008616a80150a5600842118025004203f41a08a9110ca22843d982d5002a145c1cc83c1123224cc0ca931102c6047c35c84c30b164c52012c02101fa01048c680da80430b5400a852b00d60cec89588631066219447f82d5002a145c9ca85590732016c0ac800d008a01b4a0986a70cfe43a498386dd080e09ec01080e30156017c096804f221a02b401282a106aa195c34682dd2bd60702022c517008901b633182710c3501ae0ac82d5002a14ac36b82d5002a14ac07c806b022e016c0df87b102b2187400687a1080e504c353958521d247543ec81cf12065702035c2d500cf145c00a405b80b606ac1cf806700520cb41ae405b8f620b5400a852b0a2e03e408b87a1260e4754208824500b5019e16a801509560164295851708e209c4331406580ae0b5400a80650b7e14ac28b8391123218da032c32d00ae0564119802905aa0054032852b0a2e36446c086d102821b2440e920b100a4e144018559030a063435c8ebf113e1dac6c39311098627e2032c32d00ae00a41ae4057846600a416a801500ce0cb4035852d05aa00540158057001a0194a09827b05422f4cb7b852b17e6300c36c868d29f501ae16a80150056065c16a852d0029019e16a801500560164032852d032d01962968073095e2fa202cc2d5002a000c00694130d4e0ac202bc83510ce472402b84b70a5a2f4a02bc52d00e500a601482d5002a1494296818300e602d41844045837606fc0b2827101e500a602286e905aa005402b80b5015e02cc02c8067134e30e431589ab080e14ac28b83d31032316443286d90282490c31381951142222c281802900da17c42ec806480cf016402b80b5008a02b416a8015080e017c42e4065820a208405b86512055017ea8e8e3e80af0b5400a840700ad016616a85250029015e05682d5002a000c892804500ae016478d8f151e3a003403d8f0a80b302b416a8015000644940228057086e0a940068059205252fc7e9405985aa0a9400a8437000602b4892804500ae560c00688d30b5a4e3c438800b11261f6c7ed82d5002a10dc0068fd90d1a131c260955d064d015e16a8015086e0a94006827508a6116403a8109200617843e896912c0101160ac82d5002a000c006832d04f218e436b82d5002a0cb400682790c7202d40fd403b8d1a5412017c01501f619143cd4025805e011c006916d0c6647e435986ad1d1a0dc41bb970f025e0bda00ec65703060f6c31b839107ae0e6c2df401b8c0e19c432e8f330cdd005600d8047058600541398045004a00b401d801d1cce053402b8f3700b203441df4059802a006c023804504e600ec012802d003a399c0a68f3700ae141c9cf401d80360114012801500021bcc161801d06aa0164159809f029a496c29c803d077e03243b74059858600043798015003a0d541398045004a006c023803b001a504c79b805702aa135401383bf233e57dc735401d858600540228025007600340c08529003a039a00ac01b008a0094023803b001a09e44e4801528263ffc76740458036011c016807500021bcc68a87bf058609dc13a803b06c6566ca7780670c8e19d401e83bf0476448c13194e28037011413a807500365a844ab805900bd006e022807500021bcc68a87bf058609dc13a803b05660194033836309be13c4223801a80cf0ad400683691c620a4a032ce37248242f4acd8793067e0cf41ba86bf1c462a645ec4059808a09dc01d84f11e410116022803b089600ec022844500ca016400a8f14808b019402c8015008a00ea032c059004a01949e385f480cb016400a803b09de13c4aaf4059800201640328d8b2d4213bc64d4065807609cc8564059955200ea012c03b004a016400080650c1e0a940068ac9267e3eda032c025214e410202cc025008e427202bc03b026e3cda022ce03205100ee161803a802f0b8c00b83c506c100ee00086f300ae00ec02c82e30d1a00043798057007601142ca803d00de00041d0914f10ca218c47f88f512f101662ca82e30002194c01e840b00de0e84033403b81ca0034a0982e321d24c1c36e803b0826093425b803d00de51e46b593e1186608ec3cb8d7b00b100ee00086f300ae01ac306807504ea35ec03283832b3600ec71b406580020b8c3d5800d07aa019c432840b11fe00f4240870304661b4c194806480d70004379805705c61eac012838307aa218c47a80590b4212dc71f8017079e15741b38907090201ba022c60d001a011432994130cfe039401290e90dba4f1c1b8836f068e3942022c00d008a039a033c7ab07aa219447f88f10e0501961719647013101661618025002a0ad4159800d007e016401e83b727ea0efc997828706de08ec728821d063a487c4984059858600046b683c9045e016420588ef00dd016600086f30586015c17187ab070635b41ea886110a609ec032853900b2) (q (ReplayFast.packedGroup 6 0x3c04b80951d36049c114815b03fe2414a17868d275e131c2f794e8809b0b5402083be805300347ac88b5005245d4437884305aa0ad4159800d076e4cbc9fa835703360a1c7288fcd061601347c382f902063f7412786a309c23f5a026c1c5026a1742020c0c90182071c9d5899505661dbc728403f801a000c13c8f0b1e3600fc49d807a807f000c0068f0b07f62aac20a807a800b009416a82a5001a000c01f8005008e010478a8f0b1e36013499f4041807e001402380412056010401f8005008e560c01282d5054a028482087e12771010601f8005008e00340018279065a10dc0208fd91cb63f4c34680372972131c68788710e961d1c3a285ef0bda1f4c46394b5285d010601f8005008e560c01282d5054a10dc028804f2bea209401b803f000a000c29680250f7210440239583001a09e4196838305aa0a9421b807b0802429c4378873112a435c46f825b0b620e9c32d868f096e12bc020828900b25bdc1cc8d931b0a126c29885bd1601016601285251199010616a80411a71013eac19029019a303a002c02505aa0a941c18005001a3d6400182ab1b1a10dc5fb950517123daa01fc3830a5a009416a800308a6116413a93070b6e23347b3909c800b0e0c01282d5054a00340018437015a0a741558fdb00660144076938d297e1f8c3f58d8d21ae21e422c845327aa0012012c407004a002401f909d0586497201fc02500120f7401f804f06d2016402dc95705360bfcb504059804a00240ef404f804a00240ef803f07ba0d8a01fc02500123212012c013004a00fc3de89b501e100fe01286cf09de13ac03a800d000600fc1ee85dc807f1ef40069153131e182c398841f01ad00ae1b1802d021900960108517002614b4295884d0ee200ac0128183007e010402786af03760d942338727072a050449681930d0e079a027c3ab124a158445b88b910a6204402780b5272646d43438682809f151c91d813a807f00fc49288bb116e22e44508811009e0e240a98547085e1b64247932a809f158405a91b50f3100fe0dd84ad087d009601084b70042004c296884d0056195c255852b0ee2145c0018073007e010402781b702ca03cc26987270049013e32b83ab072e0b6c3438068807f12ec1cb80e8805700842958771002614b44268517007e00ac02781c1018e01cc29986d90282062c02c849101a628ba02cc52b0ee214cc0208687099a2474061404f804214ac0098771096e00fe2d08337028a0b1c05a8393031607cc3fe86870e7d00ae2d0801303e20372010c5250a5600ac01082c3007e0e4c0278cfd01b60b3c42c88070d0e37ca027c02b007e062c16185170a5a07540278059176a145c1618cf1028200ac0c5839300b9016628b82c3007e00ac0c5852d03aa013c1c9805b00b207e402ec587080e1224056811a80b70e4c039818310b206745fc405984fa0e4c02c87790cd20f0c0a0863680b309f40c58393001a0ab440f883b0272349442a834306460b5c1af404f99f619ec1c88de7180619a413e8141103d00fe01f802b0042145c6b0852d09ea357c3d58545044602d43de8d57179605041d28125067e20149c2818d0d7226d46ac403f8056008428b852d1d8a075400482c31bd2036c1678dff180a1c4401f909d21ea41ac7d6403f816a00241ee8125067e4e0c3468f7a805700840098c6b00563b14617402b8026058c1618c21019e18ac334851718b2008463592a704fa20f4450852d0a562e4c634844f02824c4440f84c3030a064caba8c5e8043008400985250586308431586570f4a145c62c80030a5a14ac5c98c69004a1c9462f86870e75009636c8669078e086446388a311ce0092010c525004214b40ea4021804214ac1c885170c6e1b643d180130d7e00ac0c1886d02820cfcabd402b82b200aa010c2c3004200fc0278343111a0b443be8072809f195c006800304f2177422c822b0ee5009699580250d2100fe0108657075600340018437016a0a8c41988e9009e00fc30684530e263f6c2fe9030809f0f7480f40218a561d043e386870c35007e010807280270b0c009801f213a08e40588ea4803f00341d6801f009e000400a86f3051e0a3463c8d150d361fea027c3ad003e0f8c11c8f0322da0f740068003058617741b188b31db2076c470401f8586007c1d683dd07c60e0c0098239001a07d445a810d12ae211417f848b053604c474c92af28220c2c2dd804f086e000c441827908a628ea027c00d000213fc379889b04f1007e1618075075a0f74009800d0ff6000c0f69267003d004e1618e8300124d140168047047200d4006801304e60f741a782750686054408a84151f6e0a64564958300a246841f5939d0496209443780ef01d604840ad87cd009e12dc668866904fe207c0c28191031e078c2b78d58809f003456480871f7a09fc85390688027011c02782772b06000c01681ab0072004c02e89c91f1a4034801810102b211141f9404f801a177405c4035817e00f4006801503de0b5443f853904725cb41d987bd04ea3aa401a858b24a61b3c027898f0856182a022c05b0222008401484af0036011416a801500be0164b7b930708220194634862718b1017e1ae8c4e80b700840228a9110d2205c3d981590c3a0b5400a80410a3e353c05f873b005203d498d4041801a5bf200dc021096e056402082d5002a) (ReplayFast.packedGroup 6 0xad414389d90e6608742e88e5080cf007485a8005086e01c49a3830b00da1d0401a807f0c82243c033406d803a42d403884eb07720d5c01a806d25d601fc43787cf21ae4622038ca052b8a1a04954807122ea1d0443783b921be4f3a03dd23901ee407403d86cc806b00d478e407d9e2601ee3b38fd080db01b47c8407985ba0782038d5c50d0258e4954406d9ec6409c4c68fe480d3382468f806b1ed63c740348fda80d74494036806b00cd01b67cd904306024072035c68d123d01a652f902a80cf3c547e9902919623d8a032c4b51741016e91e80e1125d015e002802880a300f4404404f8f8a1baa022c01d1f1e00fc84e84eb292500fe0838125007d00ee03a803a807f00845d0402d8a5200ba00bc005002d00ae1618010802f00fc01480150356194c7628ed9002e161c3de876b0ec60f74396802b2822016c17540178b0e01d4329801500523b1476c800d035613bc23f8489005a217c40a81750ff63824ae1876d0532005c5f8403f802a004406780b50ca600fc171806f081612dc1d593e100f2351494a8dae807f12cc027803f0089013e48881ab118612cc25a865300021c4405a92950c521afc89d40459a8a12d427a403f802a004406780b5044606ac165880f011246d2010c52d0a4a001445240118022008401f80450de614ac0008c750966133a01fc03f05aa0084027806d030e12dc266404f80420144027402180ca338401084bd09a231dc02b83ad075e308467e93e1095e33d494a8cec80af015c0328ce10042002463b84bd00ce308405a83a51efd015e63b806519c20084268865700d23b1402b406780ca338401080090472066cb1a404f809e33ea02bc05719f900fe16a8021807e0084293891a8043008401f8b9b00ce015c2948c7680cf2e6c01e834d18ee2804027403f800a00fa02fc00d1e0205244169169004e016e42f805a807f00fc01e802100be019c02784d1010212f2033c6f300d5017e01e805e807f004c0388021007e017e0398673096e2ed201fc071007e000429b806719f500fe038805f0de6014401f8cfd097a13446108223016a195c901852d011101de4ab8d8b0df20002038c013004201c42948bba80e314a4039867317164f845d984af28f22ec2010c07b00e201dc63d84cd058a008425a8cea80f701dc01e8c7700ee00f426884bd010201dc01040698de6149c0348c7680ef013c03b806d8de601b407f4077809e0d3c379807100be1ec403b800100f6059c0a5855902d501ee02786f3000231ea03bc7b100be0d3c03b86210ab200940b5814a80ef01c40128c7a80e301ec0389271097a01ec03b86570f4a01f46108ac3095e33d46768687010312d4672407d802601ee938851300ef134407f8071808a1bcc036c005000101a6010800080bf0b540368cd700d2017c02b802118e501b628784b50b35017e0348cdd007a017c66c406b8a6e0002034c59b0a1e149c25b8cd880cf0114681406587a20b52027c04f096e14f402fc05105a9015e027804500ad0166092833f00b90146027804500a2015e25b82c480a3013c2d08057067e0164028891b024a01741ee801d1f59017600e8f8c80b31684009891a80af013c02b805902522e2a02cc87f00a1015e02785a100ae016448d834d12fe0e0c3d680b5096e4c040de4059869a1ef40d589b50aa6007427084ef2aea488ca57917c80af013c25b8672809f133c09d800509620f32022c04f099e0b54009813b0cae134c11383ab072e0b6c022859b252a135a027c2d5009e12dc00980fe809f013c028c4b708cd013e16a84b70ac208c429e961f0d7e19cc02784b305c5013e290808b0c22202c1998405009b00744d24045895612dc231403f8f561e8c162403b803a566a01ad02b010a4102019d33725ae35b2018c527101100be0148808800f18bc311870b000e16744ee83b7248100a600a82d4803f3eac2258030803b00b40ef401b807a0f74716800f86324f041df837905ba03244c48e6a80174c1c37540058006003401280050016011c016800f0bba09e42298118801f14ac0028035004a14b401e801f001e006c0c183a50611006e0128005006a003c01e801b2b99003e01e803500ae00d401e801b00ca18ac0228c388017101c93180058a5a009416a82a5000610dc002863908a6116403a82750c62189498385b70bc2002c007802905aa0ad42418f670156460401786b30e7e1dec00d854b1c220072014c00d116a38148368a3a801f000c012800504ea14b431c82d51e221494017400b8bc20b54152800d1fb63c74818906d2055001601282d5054a00340018437000a002c7b590411fb63c7401980ed297d002e21b8003001a009416a82a5000a011cac190411fb640ac78e8ea727710016006802500060b541528005001e002c0238f15009e3f4a007c21f2b05002e002800b004a0b541528003001e013c78a400f800a002c012800305aa0a9421b844d001e3c6c7b4902f00a252f49ea400f8076159c78b400b801a000c7e98f0b1fb23d6422685d700663f540768e5c800b001401282d5054a003401f800b203a1a947e8400b804a0b54152803f086e0014006800304f2002c028968b11a621bc86b856904b1002eb45832d05aa0a940068fd900522aac7c388d310de21e443890df10021f4c0268fcb0c82396c01b83bf076e06ac1ab82850016))) (q (ReplayFast.packedGroup 5 0x9dc03a82d9003a015c01d8915000e0024292800a801346cc017803d077e27142bf8014800f0d8c02b8639000e1c5c3f8800901bd000e02b800323663db407f40038006006a002c2750009002e229800a803f5abc3664015a01e40443a4900a80230054008400b80160042003c0070021003e1528c78801319fc00840038006001416a8279001a097c07f80090a5631f2004cf6d000b09cc002800909de3822004c00500120f7400e801e800b00a42c38005001e009c00483dd0052068c29c91530ed61cbc413826b008500a6002800907ba01bc04e800f1011009e1a68008801f49c4004c0050012003c013802f003a00a4275801f803e02f2014c03d017a00740be8c90804f0014004800f04d600bc2bf8027203a17fc01a4027807a01bc2d0839d266e00cc555817c803700a4018400f800a00bc2938005005220240078009007a00741db819b021e206a007c005005220240028027001208ec01e82e306aa00a419682d51742324c6559711076e0654548819b1946219426a884705ae006c1834009801200dc00780630179003e0048037034600140074037800a00a40288005004e00241358037247202f201bc35506160bf480e8f130d9a3bdc7e840358d9a3c4c01b804e801f4d5404986cd1e26560c01b800e804f0014016400f84d6013a004c00500520124404400584e600d40238005003a003c1f283dd00120cb4292852d0a2e14ac01384eb03c618cc0c282c3068603fc22b80110042033c11484b7078e49dc0ff8c831972323442795f2804f0f7402989e52286519a007c009086e0074757852504d600d40239583082a162486080c105aa174422f8e4501c6238c007804f227e324401393ab2c064ff40308421025e2792007c2d50082003c3e2805a806b274400440279ac61e3c84a4009804e01140238005003a09ac21b852d00121ae401f8eff1f0e019c7ce400987ba00744f2834310be00241724027803a011402384152b06001413584370a2e3abc2928035004e013c07f95cd182a12dc2b94027877e1d643ae80270d9e0b541da80910fd20a2402a403584d601140238eaf061600d4292801d082a560c002843700962a6403d404fa03a01f4366404b877e1d04025814d009d012eae285af2ad501160258407003a14b41ee800504d610dc03486b909d60b0c0838045007e456c3bb81af1dea1a2c7a940698096101c00e83dd000a09ac034404b886e09ac00e840700960014757830b006a44c403540679f361a2c7c8404b803a019c203804b08be12242d3848309123abc931831907724a7c054807880cf00741358407009614b403383bf1cb20b5429283b50566) (q (ReplayFast.packedGroup 4 0x5a82010c003000e004c004800100b2058425881628037000c00380010de60044004833f066601cc4bf893f001e017c00bc2d109620fb200ac66700dd002e0038657201e000c00386570002002419f833300e6002c026888107d9002e001800700260064642809a8013000c0038025000649c40018009000f001400180070016149c2b8852900e6016474181068017001c29280030056001c294801701fe019400180ff0cd20f1c00e800700160174092810701aa005425a8c8b0a2a1c9c1e58ca2802b001c29380ff096a32aa005c0ff000e149c25a8e2a800f001400180070af603fc0058571002a163cb96810700b212c401083d8802b000c003800b0ae2007407f802b0cd20f1c404802100b2041c06a853b0a2e1c9c1e582548017000c07f80070af61ec4005858f02ce052c0c385590a7605ac00a400b8a56001c2bd83d921920052003c01b0016008407f8005000e12dc0018cc719920164b968106803714ac005c0ff096e002a003c809000e00140108003003a187c083823901aa00e492c810a800f000c4048021000e0f7407f84b7198e1afc19f900f202201d48a4401781fe00f42c784b500dd00562978072801703fc25a8ca68013004c00b8009096e11941714009988a12d431540078a562022001c0030a5a00b4001c0050006) (ReplayFast.packedGroup 3 0xa000c0038025000600240038001001600341ad80130a5206ec02c8072801b000c003800100161bcc0088009003a004c0dd805900e608fc00695a9028a25fc49f800f0a8e009c02f8a0d029e3a7c011400d800608fc00e8007028e002c004801303760e941718001001a0ccc0a7953b009a3c049ee843304ee00643c2801f18ae323c03b400b8006001c00080090026002c01e9157070614a4039833f00b2037436d81610d7e183c272400b8006001c009801d00021bcc00880090016005400d802100e608fc4bf893f001e017c0138a0d1d3e005c011850909621512011c023000d009e00180130032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39569 : (runProg 6 (evenMask 217) (s39569,get4 s39569 0) p39569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  intro h18 h26 h40 h82 h84 h86 h88 h102 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R (R Z7227 u18 18) u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z4354,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1735 u38 38),Z5051,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2632 113),Z5872,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3647,Z7643,(R u84 Z179 84)⟩,⟨Z1046,Z4585,Z1046,Z1046⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5346 u86 86),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2855,(R (R Z6202 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨(R u26 Z1307 26),(R Z4786 u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2211 u44 44),Z5507,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3095 u44 44),Z6737,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),Z4110,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1499,Z4900,Z1499,Z1499⟩,⟨(R u102 Z2388 102),Z5739,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3247 63),Z6992,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3464,(R (R Z7247 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z4450,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1798,Z5098,Z1798,Z1798⟩,⟨Z2681,Z6019,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R Z7728 u118 118),(R u65 Z227 65)⟩,⟨(R Z1100 u24 24),Z4696,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5374 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2929 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u26 Z462 26),Z3883,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1382,Z4810,Z1382,Z1382⟩,⟨(R u108 Z2277 108),Z5629,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u63 Z3125 63),(R Z6791 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4158,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R Z4942 u86 86),Z1515,Z1515⟩,⟨Z2454,Z5765,Z2454,Z2454⟩,⟨Z3264,Z7057,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3542,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),Z4502,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 Z1825 40),Z5149,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2707 49),Z6112,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3763,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1181,Z4724,Z1181,Z1181⟩,⟨(R u40 (R Z2056 u38 38) 40),(R Z5410 u86 86),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R Z2986 u42 42),Z6472,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z519 15),Z4006,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1413,Z4848,Z1413,Z1413⟩,⟨Z2313,Z5664,Z2313,Z2313⟩,⟨Z3177,(R Z6854 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z697,(R Z4266 u86 86),Z697,Z697⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4983,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z5788,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),Z7149,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7433,(R u65 Z127 65)⟩,⟨(R u84 Z949 84),Z4548,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1871,Z5184,Z1871,Z1871⟩,⟨(R Z2778 u38 38),(R (R Z6174 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3814,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1277,Z4748,Z1277,Z1277⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5460,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3049 127),Z6600,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z586,Z4048,Z586,Z586⟩,⟨Z1469,Z4877,Z1469,Z1469⟩,⟨Z2364,Z5704,Z2364,Z2364⟩,⟨Z3222,(R (R Z6906 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨Z719,(R Z4306 u86 86),Z719,Z719⟩,⟨(R u88 Z1646 88),Z5018,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2549 49),Z5855,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R (R Z7190 u18 18) u82 82),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3437,(R (R Z7232 u18 18) u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z746 79),Z4362,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1750 102),Z5055,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2636 113),Z5956,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3665,(R Z7658 u118 118),(R u84 Z186 84)⟩,⟨Z1064,Z4634,Z1064,Z1064⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5352 u86 86),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u40 Z2865 40),(R (R Z6211 u18 18) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R Z4791 u86 86),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R u108 Z2218 108),Z5600,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3101,(R Z6746 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z620 15),Z4118,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1503,(R Z4905 u86 86),Z1503,Z1503⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5744,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3251 127),(R (R Z7038 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R (R Z7254 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),Z4458,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1810,Z5125,Z1810,Z1810⟩,⟨Z2685,Z6032,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z238 65),Z3735,Z7738,(R u65 Z238 65)⟩,⟨Z1142,Z4704,Z1142,Z1142⟩,⟨(R u40 Z2037 40),(R Z5379 u86 86),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u113 Z2946 113),Z6303,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z486,Z3915,Z486,Z486⟩,⟨Z1392,Z4828,Z1392,Z1392⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5643,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3136 63),Z6826,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z669,Z4174,Z669,Z669⟩,⟨(R u26 Z1519 26),(R Z4949 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u108 Z2499 108),Z5775,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3268 63),(R Z7080 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,Z7296,(R u65 Z70 65)⟩,⟨Z810,Z4514,Z810,Z810⟩,⟨Z1834,Z5155,Z1834,Z1834⟩,⟨(R u113 Z2743 113),Z6126,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3769,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 Z1216 88),Z4732,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2107 u42 42),(R Z5414 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3002,Z6530,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z544 79),Z4018,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1428 84),Z4854,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2326,Z5670,Z2326,Z2326⟩,⟨Z3194,(R Z6881 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z706,(R Z4274 u86 86),Z706,Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4990,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z5826,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R Z7170 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z139,Z3618,(R Z7486 u118 118),Z139⟩,⟨Z969,Z4560,Z969,Z969⟩,⟨(R u102 Z1899 102),Z5188,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),(R (R Z6185 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3827,Z353,Z353⟩,⟨(R Z1285 u90 90),Z4753,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5471,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3057 127),Z6663,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4062,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1478,Z4881,Z1478,Z1478⟩,⟨(R u102 Z2376 102),Z5709,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3227 u118 118),(R (R Z6914 u18 18) u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z723,Z4318,Z723,Z723⟩,⟨Z1655,Z5032,Z1655,Z1655⟩,⟨(R (R Z2593 u82 82) u118 118),Z5859,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3357,(R (R Z7194 u18 18) u82 82),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R (R Z7237 u18 18) u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z4424,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R Z5078 u86 86),Z1765,Z1765⟩,⟨Z2668,(R (R Z5964 u18 18) u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z200 1),Z3689,(R Z7685 u118 118),(R u1 Z200 1)⟩,⟨(R Z1072 u86 86),Z4648,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2003,(R Z5362 u86 86),Z2003,Z2003⟩,⟨(R Z2881 u24 24),(R (R Z6220 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z4796 u86 86),Z1356,Z1356⟩,⟨Z2235,Z5607,Z2235,Z2235⟩,⟨Z3110,(R (R Z6752 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z633 15),Z4130,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u26 Z1507 26),Z4916,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5748,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3527,(R (R (R Z7263 u18 18) u82 82) u118 118),Z35⟩,⟨(R u15 Z767 15),Z4468,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,Z5135,Z1814,Z1814⟩,⟨(R u84 Z2689 84),Z6056,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨Z255,Z3746,Z7795,Z255⟩,⟨(R u88 Z1156 88),Z4710,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2047 40),(R Z5393 u86 86),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2955 113),Z6407,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z498 106),Z3980,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u26 Z1397 26),Z4836,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u108 Z2285 108),Z5649,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3153 127),Z6835,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,Z4180,Z689,Z689⟩,⟨Z1536,Z4958,Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z5780,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z7107,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R Z7351 u118 118),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4532,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,Z5169,Z1848,Z1848⟩,⟨Z2757,Z6148,Z2757,Z2757⟩⟩,⟨⟨(R u15 Z309 15),Z3793,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4738,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2113 106),Z5439,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3013 u90 90),Z6548,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),Z4032,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1439,Z4858,Z1439,Z1439⟩,⟨Z2343,Z5684,Z2343,Z2343⟩,⟨Z3199,Z6889,Z3199,Z3199⟩⟩,⟨⟨Z711,(R Z4294 u86 86),Z711,Z711⟩,⟨Z1606,Z5004,Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z5831,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R (R Z7177 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z159,Z3633,Z7587,Z159⟩,⟨(R u84 Z1004 84),Z4574,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1906 102),Z5192,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2837 127),(R (R Z6191 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3832,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1291 26),Z4760,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5495,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3068,(R Z6695 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z600 108),Z4078,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1482,Z4891,Z1482,Z1482⟩,⟨(R u106 Z2380 106),Z5715,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3233 63),Z6935,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4328,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5042,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z5864,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R (R Z7242 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4432,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,(R Z5084 u86 86),Z1788,Z1788⟩,⟨(R Z2673 u20 20),Z5994,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3697,(R Z7695 u118 118),(R u1 Z213 1)⟩,⟨Z1085,Z4684,Z1085,Z1085⟩,⟨Z2022,(R Z5369 u86 86),Z2022,Z2022⟩,⟨Z2912,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,Z4803,Z1370,Z1370⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5614,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3116 108),(R (R Z6760 u18 18) u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4146,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1511 26),Z4920,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5752,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7049 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R (R Z7280 u18 18) u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),Z4476,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1819 40),Z5144,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u84 Z2693 84),(R (R Z6102 u18 18) u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R Z270 u38 38),Z3759,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1162 88),Z4716,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R Z2051 u38 38) 40),(R Z5404 u86 86),(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,⟨Z2965,Z6456,Z2965,Z2965⟩⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,⟨Z1404,Z4844,Z1404,Z1404⟩,⟨(R u108 Z2293 108),Z5655,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R u127 Z3164 127),Z6844,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z693,Z4188,Z693,Z693⟩,⟨(R Z1549 u90 90),Z4964,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2526 113),Z5784,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3292 127),Z7127,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3594,Z7423,(R u65 Z116 65)⟩,⟨(R Z938 u20 20),Z4540,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1858 108),Z5179,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2771,Z6168,Z2771,Z2771⟩⟩,⟨⟨(R u79 Z334 79),Z3800,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1236 26),Z4743,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2128,Z5450,Z2128,Z2128⟩,⟨(R u63 Z3024 63),Z6579,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z565,Z4040,Z565,Z565⟩,⟨Z1452,Z4864,Z1452,Z1452⟩,⟨Z2348,Z5698,Z2348,Z2348⟩,⟨Z3210,(R (R Z6901 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨Z715,(R Z4301 u86 86),Z715,Z715⟩,⟨(R Z1630 u24 24),Z5011,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2543 49),Z5835,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R (R Z7185 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3641,Z7639,(R Z167 u20 20)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4578,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u102 Z1957 102),(R Z5324 u86 86),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2847 127),(R (R Z6196 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3854,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u26 Z1298 26),Z4765,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u106 Z2182 106),Z5503,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3086,Z6716,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z606 108),Z4092,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1494,Z4896,Z1494,Z1494⟩,⟨Z2384,Z5729,Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z6978,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4332,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5047,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z5868,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R (R Z7217 u18 18) u82 82),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,(R (R Z7228 u18 18) u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4356,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u42 42),Z5052,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2633 113),(R (R Z5886 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3649,Z7649,(R u84 Z181 84)⟩,⟨Z1048,Z4586,Z1048,Z1048⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5348 u86 86),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2859,(R (R Z6203 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 (R Z1310 u18 18) 26),(R Z4787 u86 86),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨(R Z2212 u44 44),Z5508,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),Z6738,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z612,Z4112,Z612,Z612⟩,⟨Z1500,Z4901,Z1500,Z1500⟩,⟨(R u102 Z2389 102),Z5740,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3248 127),Z6997,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R (R Z7248 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z4452,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1800,Z5099,Z1800,Z1800⟩,⟨(R u84 Z2682 84),(R Z6024 u118 118),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R Z7730 u118 118),(R u65 Z232 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4698,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2029,(R Z5376 u86 86),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z465 26),Z3884,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1388,Z4811,Z1388,Z1388⟩,⟨(R u108 Z2278 108),Z5630,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3126 63),Z6818,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4170,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,(R Z4944 u86 86),Z1516,Z1516⟩,⟨(R Z2477 u44 44),Z5766,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),Z7065,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R (R Z7291 u18 18) u82 82),(R u65 Z65 65)⟩,⟨(R u79 Z792 79),Z4506,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1828,Z5152,Z1828,Z1828⟩,⟨(R u49 Z2719 49),Z6120,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z284,Z3764,Z284,Z284⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4726,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2083,(R Z5411 u86 86),Z2083,Z2083⟩,⟨Z2992,Z6483,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),Z4008,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1425 84),Z4849,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2314,Z5666,Z2314,Z2314⟩,⟨Z3185,Z6855,Z3185,Z3185⟩⟩,⟨⟨Z702,(R Z4268 u86 86),Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4987,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z5823,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),Z7160,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R Z7442 u118 118),(R u65 Z128 65)⟩,⟨(R u84 Z950 84),Z4550,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1892 u38 38),Z5185,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z6176 u18 18) u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3817,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1280,Z4749,Z1280,Z1280⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5467,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3050 127),Z6619,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4050,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1470,Z4878,Z1470,Z1470⟩,⟨(R (R Z2369 u38 38) u42 42),Z5705,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3224 u118 118),(R (R Z6907 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z720,(R Z4308 u86 86),Z720,Z720⟩,⟨(R u88 Z1647 88),Z5019,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2569 113),Z5856,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R (R Z7191 u18 18) u82 82),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3439,(R (R Z7234 u18 18) u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z4366,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1751 102),Z5056,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2645,Z5960,Z2645,Z2645⟩⟩,⟨⟨(R u84 Z187 84),Z3668,(R Z7665 u118 118),(R u84 Z187 84)⟩,⟨Z1065,Z4636,Z1065,Z1065⟩,⟨Z1977,(R Z5353 u86 86),Z1977,Z1977⟩,⟨Z2870,(R (R Z6212 u18 18) u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z4793 u86 86),Z1341,Z1341⟩,⟨(R u108 Z2223 108),Z5604,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),(R (R Z6748 u18 18) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4120,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z4906,Z1504,Z1504⟩,⟨(R u106 Z2393 106),Z5745,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3252 127),(R (R Z7040 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R (R (R Z7255 u18 18) u82 82) u118 118),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),Z4460,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1811,Z5127,Z1811,Z1811⟩,⟨(R u84 Z2686 84),(R (R Z6034 u18 18) u82 82),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R Z7739 u118 118),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),Z4706,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2038 40),(R Z5380 u86 86),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2947 113),Z6304,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3974,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1393,Z4833,Z1393,Z1393⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5646,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6827 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4175,Z671,Z671⟩,⟨Z1520,(R Z4950 u86 86),Z1520,Z1520⟩,⟨(R Z2504 u104 104),Z5776,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3269 63),Z7095,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3574,Z7332,(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4516,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1837 40),Z5156,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2744 113),Z6132,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3771,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1218 88),Z4733,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),(R Z5415 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3003 106),Z6535,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z545 79),Z4020,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u84 Z1429 84),Z4855,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2329,Z5671,Z2329,Z2329⟩,⟨Z3195,Z6882,Z3195,Z3195⟩⟩,⟨⟨Z707,(R Z4276 u86 86),Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4998,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z5827,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3316,(R (R Z7173 u18 18) u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z141,Z3619,Z7567,Z141⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4570,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u102 Z1900 102),Z5189,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2820 63),(R (R Z6186 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u40 Z360 40),Z3828,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1286 u90 90),Z4756,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5472,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6668 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4070,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1479,Z4882,Z1479,Z1479⟩,⟨Z2377,Z5712,Z2377,Z2377⟩,⟨(R Z3228 u118 118),(R (R (R Z6915 u18 18) u82 82) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z726 15),Z4320,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5033,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z5860,Z2594,Z2594⟩,⟨Z3359,(R (R Z7196 u18 18) u82 82),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R (R Z7238 u18 18) u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4426,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,(R Z5080 u86 86),Z1770,Z1770⟩,⟨(R Z2670 u20 20),Z5972,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3690,(R Z7687 u118 118),(R u1 Z201 1)⟩,⟨(R Z1074 u86 86),Z4676,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2015,(R Z5363 u86 86),Z2015,Z2015⟩,⟨(R u88 Z2892 88),(R (R Z6222 u18 18) u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R Z4797 u86 86),Z1364,Z1364⟩,⟨Z2241,Z5609,Z2241,Z2241⟩,⟨(R u108 Z3111 108),(R (R Z6753 u18 18) u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4138,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,Z4917,Z1508,Z1508⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5749,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R (R Z7264 u18 18) u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),Z4470,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1815,Z5138,Z1815,Z1815⟩,⟨Z2690,Z6063,Z2690,Z2690⟩⟩,⟨⟨Z259,Z3747,Z259,Z259⟩,⟨(R u88 Z1158 88),Z4711,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2048 40),(R Z5394 u86 86),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u113 Z2956 113),Z6412,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z500 106),(R Z3986 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u26 Z1398 26),Z4837,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u108 Z2286 108),Z5650,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u127 Z3154 127),Z6836,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,Z4182,Z690,Z690⟩,⟨Z1542,Z4961,Z1542,Z1542⟩,⟨(R u49 Z2518 49),Z5781,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),Z7114,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7353,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4534,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z1852 108),Z5170,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2762,Z6153,Z2762,Z2762⟩⟩,⟨⟨(R u15 Z320 15),Z3794,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1228 88),Z4739,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2115 106),Z5440,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3018,Z6555,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z4034,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u84 Z1440 84),Z4860,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2344,Z5685,Z2344,Z2344⟩,⟨Z3200,Z6891,Z3200,Z3200⟩⟩,⟨⟨Z712,(R Z4296 u86 86),Z712,Z712⟩,⟨(R Z1627 u24 24),Z5008,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2540 113),Z5832,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R (R Z7178 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3635,Z7633,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4575,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u102 Z1907 102),(R Z5315 u86 86),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2840 127),(R (R Z6192 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3842,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u26 Z1292 26),Z4762,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5496,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3071,(R Z6703 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z601 108),Z4080,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1483,Z4893,Z1483,Z1483⟩,⟨(R u106 Z2381 106),Z5716,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3234 63),Z6960,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4329,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5043,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z5865,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,(R (R Z7201 u18 18) u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R (R Z7244 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4438,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1789,(R Z5085 u86 86),Z1789,Z1789⟩,⟨Z2678,Z6000,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z221 65),Z3701,Z7702,(R u65 Z221 65)⟩,⟨Z1086,Z4688,Z1086,Z1086⟩,⟨(R Z2024 u104 104),(R Z5370 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,Z4805,Z1371,Z1371⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5615,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3117 108),(R (R Z6761 u18 18) u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4148,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1512 26),(R Z4937 u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5762,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R (R Z7287 u18 18) u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),Z4482,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1821,Z5145,Z1821,Z1821⟩,⟨Z2694,(R (R Z6103 u18 18) u82 82),Z2694,Z2694⟩⟩,⟨⟨(R Z272 u38 38),Z3760,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1165 88),Z4718,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R Z5405 u86 86),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨Z2966,Z6460,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z513 15),Z4000,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1406 26),Z4845,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2295,Z5658,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z6845,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z694,(R Z4254 u86 86),Z694,Z694⟩,⟨(R Z1550 u86 86),Z4965,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2527 113),Z5785,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3293 127),Z7133,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,Z7426,(R u65 Z117 65)⟩,⟨(R Z940 u20 20),Z4542,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1859 108),Z5180,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2774 u38 38),(R (R Z6169 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3810,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1261,Z4745,Z1261,Z1261⟩,⟨Z2135,Z5451,Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6580,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z567,Z4042,Z567,Z567⟩,⟨Z1465,Z4865,Z1465,Z1465⟩,⟨Z2351,Z5699,Z2351,Z2351⟩,⟨Z3213,(R (R Z6902 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨Z716,(R Z4302 u86 86),Z716,Z716⟩,⟨(R Z1631 u24 24),Z5013,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2544 49),Z5836,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3642,Z7640,(R u84 Z173 84)⟩,⟨Z1023,Z4579,Z1023,Z1023⟩,⟨(R u102 Z1959 102),(R Z5326 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2849 127),(R (R Z6198 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3858,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u26 Z1300 26),Z4766,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u106 Z2187 106),Z5504,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3092 u44 44),Z6720,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4098,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1495,Z4897,Z1495,Z1495⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5730,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3241 63),(R Z6980 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4338,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,Z5048,Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z5869,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,(R (R Z7224 u18 18) u82 82),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R (R Z7229 u18 18) u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4358,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5053,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z5915,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3661,(R Z7650 u118 118),(R u84 Z183 84)⟩,⟨Z1049,Z4587,Z1049,Z1049⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z5349 u86 86),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2860,(R (R Z6204 u18 18) u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1311 26),(R Z4788 u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2214 u44 44),Z5588,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),Z6744,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z618,Z4114,Z618,Z618⟩,⟨(R u26 Z1501 26),Z4902,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2390,Z5742,Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R Z7032 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R (R Z7249 u18 18) u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4454,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,Z5117,Z1808,Z1808⟩,⟨(R u84 Z2683 84),Z6028,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3724,Z7731,(R u65 Z233 65)⟩,⟨Z1129,Z4700,Z1129,Z1129⟩,⟨(R u40 Z2035 40),(R Z5377 u86 86),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u113 Z2940 113),Z6248,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z471 26),Z3885,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1389,Z4812,Z1389,Z1389⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5639,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u63 Z3127 63),Z6819,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4172,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1517 26),(R Z4947 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u108 Z2492 108),Z5767,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3266 63),Z7069,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3564,(R (R (R Z7292 u18 18) u82 82) u118 118),(R u65 Z66 65)⟩,⟨(R u79 Z793 79),Z4510,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z1830 40),Z5153,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2738 113),Z6122,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3765,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4728,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2095,(R Z5412 u86 86),Z2095,Z2095⟩,⟨(R u106 Z2994 106),(R Z6488 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4010,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1426,Z4851,Z1426,Z1426⟩,⟨Z2318,Z5668,Z2318,Z2318⟩,⟨Z3186,Z6878,Z3186,Z3186⟩⟩,⟨⟨Z703,(R Z4270 u86 86),Z703,Z703⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4988,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z5824,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),Z7167,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z7444,(R u65 Z129 65)⟩,⟨(R u84 Z951 84),Z4552,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1894 u38 38),Z5186,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R (R Z6182 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3823,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),Z4750,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2170 106),Z5469,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3051 127),(R Z6624 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4058 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1471,Z4879,Z1471,Z1471⟩,⟨(R (R Z2374 u38 38) u42 42),Z5706,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R Z3225 u118 118),(R (R Z6908 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z721,(R Z4310 u86 86),Z721,Z721⟩,⟨(R u88 Z1649 88),Z5020,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2570 113),Z5857,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R (R Z7192 u18 18) u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R (R Z7235 u18 18) u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4368,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5076 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2647,(R (R Z5962 u18 18) u82 82),Z2647,Z2647⟩⟩,⟨⟨Z189,Z3670,(R Z7683 u118 118),Z189⟩,⟨(R Z1070 u86 86),Z4638,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1978 40),(R Z5359 u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u40 Z2871 40),(R (R Z6218 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z4794 u86 86),Z1343,Z1343⟩,⟨(R u108 Z2224 108),Z5605,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),(R (R Z6749 u18 18) u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4126 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1505 26),Z4910,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u102 Z2394 102),Z5746,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3253 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R (R Z7256 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4462,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1812,Z5128,Z1812,Z1812⟩,⟨Z2687,(R (R Z6035 u18 18) u82 82),Z2687,Z2687⟩⟩,⟨⟨Z247,Z3743,Z7791,Z247⟩,⟨(R Z1153 u24 24),Z4708,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2039 40),(R Z5381 u86 86),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2952 113),Z6339,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3976,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1394,Z4834,Z1394,Z1394⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5647,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3151 127),Z6829,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z678,Z4176,Z678,Z678⟩,⟨Z1529,(R Z4951 u86 86),Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z5778,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z7096,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z7340,Z88⟩,⟨(R u49 (R u1 Z830 1) 49),Z4522,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z1846 108),Z5167,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2745 113),Z6136,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3773,Z300,Z300⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4735 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u106 Z2110 106),(R Z5416 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3005 106),Z6539,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4026,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1437 84),Z4856,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2339,Z5681,Z2339,Z2339⟩,⟨Z3196,(R Z6883 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z708,(R Z4282 u86 86),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),Z4999,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z5828,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R (R Z7175 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z146,Z3620,Z7577,Z146⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4572,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u102 Z1901 102),Z5190,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2826 63),(R (R Z6188 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u40 Z366 40),Z3829,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1287,Z4757,Z1287,Z1287⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5484,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3062 127),Z6672,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z593,Z4072,Z593,Z593⟩,⟨Z1480,Z4889,Z1480,Z1480⟩,⟨Z2378,Z5713,Z2378,Z2378⟩,⟨(R Z3229 u118 118),(R (R Z6916 u18 18) u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),Z4322,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5034,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2595 49),Z5861,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3372,(R (R Z7198 u18 18) u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R (R Z7239 u18 18) u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z4428,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1786,(R Z5082 u86 86),Z1786,Z1786⟩,⟨(R Z2671 u20 20),Z5980,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z206 1),Z3691,Z7688,(R u1 Z206 1)⟩,⟨Z1075,Z4678,Z1075,Z1075⟩,⟨Z2016,(R Z5365 u86 86),Z2016,Z2016⟩,⟨(R u88 Z2903 88),(R (R Z6224 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R Z4798 u86 86),Z1366,Z1366⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5612,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3113 108),(R (R Z6754 u18 18) u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z643,Z4140,Z643,Z643⟩,⟨Z1509,Z4918,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5750,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7045 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3531,(R (R Z7269 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),Z4472,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,Z5140,Z1817,Z1817⟩,⟨(R u84 Z2691 84),Z6085,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨(R u88 Z1159 88),Z4712,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2049 40),(R Z5395 u86 86),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2958 113),Z6448,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z3988 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1400,Z4839,Z1400,Z1400⟩,⟨(R u108 Z2287 108),Z5652,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3162 127),Z6838,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,Z4184,Z691,Z691⟩,⟨(R (R Z1547 u86 86) u90 90),Z4962,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),Z5782,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),Z7117,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7411,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4536,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z1853 108),Z5171,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2766,Z6159,Z2766,Z2766⟩⟩,⟨⟨(R u79 Z328 79),Z3795,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4740,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2116 106),Z5441,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3019 63),Z6559,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4036,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1443 u90 90),Z4862,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2345,Z5686,Z2345,Z2345⟩,⟨Z3201,Z6898,Z3201,Z3201⟩⟩,⟨⟨Z713,(R Z4298 u86 86),Z713,Z713⟩,⟨(R Z1628 u24 24),Z5009,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,Z5833,Z2541,Z2541⟩,⟨Z3321,(R (R Z7179 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3637,Z7634,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4576,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1923,(R Z5317 u86 86),Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R (R Z6194 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3847,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u26 Z1294 26),Z4763,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 Z2180 106),Z5499,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3073,Z6713,Z3073,Z3073⟩⟩,⟨⟨Z602,Z4082,Z602,Z602⟩,⟨Z1490,Z4894,Z1490,Z1490⟩,⟨(R u102 Z2382 102),Z5726,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3235 63),Z6970,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4330,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5044,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),Z5866,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3392,(R (R Z7215 u18 18) u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R (R Z7245 u18 18) u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z4446,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1796,(R Z5086 u86 86),Z1796,Z1796⟩,⟨Z2679,Z6007,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z225 65),Z3703,(R Z7703 u118 118),(R u65 Z225 65)⟩,⟨Z1096,Z4692,Z1096,Z1096⟩,⟨(R Z2025 u104 104),(R Z5371 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,⟨Z1377,Z4808,Z1377,Z1377⟩,⟨(R u108 Z2274 108),Z5616,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3119,(R (R (R Z6762 u18 18) u82 82) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z648 79),Z4150,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1513 26),(R Z4939 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5763,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,(R (R (R Z7288 u18 18) u82 82) u118 118),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),Z4494,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1822,Z5146,Z1822,Z1822⟩,⟨Z2700,(R (R Z6104 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨Z275,Z3761,Z275,Z275⟩,⟨Z1168,Z4720,Z1168,Z1168⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z5408 u86 86),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z2976,Z6464,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z517 15),Z4002,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u26 Z1407 26),Z4846,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2300,Z5659,Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6852,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z695,(R Z4262 u86 86),Z695,Z695⟩,⟨(R (R Z1551 u86 86) u90 90),Z4980,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2528 113),Z5786,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3294 127),Z7134,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,Z7428,(R u65 Z118 65)⟩,⟨(R Z941 u20 20),Z4544,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1864 108),Z5182,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2776 u38 38),(R (R Z6170 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3811,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1273,Z4746,Z1273,Z1273⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5452,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3037 63),Z6587,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z573,Z4044,Z573,Z573⟩,⟨Z1467,Z4866,Z1467,Z1467⟩,⟨Z2352,Z5702,Z2352,Z2352⟩,⟨Z3216,(R (R Z6904 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨Z717,(R Z4303 u86 86),Z717,Z717⟩,⟨(R u88 Z1643 88),Z5016,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2546 49),Z5853,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R (R Z7187 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3644,(R Z7641 u118 118),(R u84 Z175 84)⟩,⟨Z1025,Z4580,Z1025,Z1025⟩,⟨(R u102 Z1968 102),(R Z5341 u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2850 127),(R (R Z6199 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3859,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u26 Z1301 26),Z4767,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2189,Z5505,Z2189,Z2189⟩,⟨Z3093,Z6727,Z3093,Z3093⟩⟩,⟨⟨(R u108 Z609 108),Z4100,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1496,Z4898,Z1496,Z1496⟩,⟨(R u106 Z2386 106),Z5731,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3242 63),Z6981,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4346,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5049,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2623 113),Z5870,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R (R Z7230 u18 18) u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),Z4360,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5054,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2635 113),Z5943,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3663,Z7657,(R u84 Z184 84)⟩,⟨Z1063,Z4588,Z1063,Z1063⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5350 u86 86),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u40 Z2862 40),(R (R Z6210 u18 18) u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3864,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 (R Z1312 u18 18) 26),(R Z4789 u86 86),(R u26 (R Z1312 u18 18) 26),(R u26 (R Z1312 u18 18) 26)⟩,⟨(R u108 Z2217 108),Z5598,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),Z6745,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4116,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1502,Z4903,Z1502,Z1502⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5743,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3250 127),(R (R Z7037 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R (R Z7253 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4456,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z5123,Z1809,Z1809⟩,⟨Z2684,Z6031,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R Z7732 u118 118),(R u65 Z237 65)⟩,⟨Z1141,Z4702,Z1141,Z1141⟩,⟨(R u40 Z2036 40),(R Z5378 u86 86),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u113 Z2943 113),Z6292,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3886,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1390,Z4827,Z1390,Z1390⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5640,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3128 63),Z6820,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4173,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1518 26),(R Z4948 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u108 Z2493 108),Z5774,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3267 63),Z7079,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7295,(R u65 Z68 65)⟩,⟨(R u79 Z794 79),Z4512,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z1831 40),Z5154,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2739 113),Z6124,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3767,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4730,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2104 u42 42),(R Z5413 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z2997 106),Z6492,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z543 79),Z4012,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1427,Z4853,Z1427,Z1427⟩,⟨Z2319,Z5669,Z2319,Z2319⟩,⟨Z3192,(R Z6879 u118 118),Z3192,Z3192⟩⟩,⟨⟨Z705,(R Z4272 u86 86),Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4989,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z5825,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),(R Z7168 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3617,(R Z7451 u118 118),(R u65 Z130 65)⟩,⟨(R u84 Z952 84),Z4558,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1896 u38 38),Z5187,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z6184 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3826,Z349,Z349⟩,⟨(R Z1283 u90 90),(R Z4752 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2171 106),Z5470,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3056 127),Z6628,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4060 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1473,Z4880,Z1473,Z1473⟩,⟨(R u106 Z2375 106),Z5707,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3226,(R (R Z6913 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨Z722,(R Z4312 u86 86),Z722,Z722⟩,⟨(R u88 Z1650 88),Z5030,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2575 113),Z5858,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3353,(R (R Z7193 u18 18) u82 82),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R (R (R Z7236 u18 18) u82 82) u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),Z4422,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5077 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2664,(R (R Z5963 u18 18) u82 82),Z2664,Z2664⟩⟩,⟨⟨Z194,Z3686,Z7684,Z194⟩,⟨(R Z1071 u86 86),Z4640,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1983 40),(R Z5360 u86 86),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u40 Z2873 40),(R (R Z6219 u18 18) u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z4795 u86 86),Z1355,Z1355⟩,⟨(R u108 Z2225 108),Z5606,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3109 108),(R (R Z6751 u18 18) u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4128 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u26 Z1506 26),Z4911,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2401,Z5747,Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R (R Z7042 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R (R Z7262 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4466,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1813,Z5134,Z1813,Z1813⟩,⟨(R u84 Z2688 84),(R (R Z6036 u18 18) u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z250,Z3745,(R Z7794 u118 118),Z250⟩,⟨(R Z1154 u24 24),Z4709,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2040 40),(R Z5392 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2953 113),Z6404,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z496,Z3978,Z496,Z496⟩,⟨(R u26 Z1395 26),Z4835,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5648,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3152 127),Z6830,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,Z4178,Z688,Z688⟩,⟨Z1530,Z4953,Z1530,Z1530⟩,⟨(R u49 Z2510 49),Z5779,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),Z7104,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R Z7341 u118 118),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4524,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1847,Z5168,Z1847,Z1847⟩,⟨(R Z2750 u118 118),Z6140,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3774,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4736,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2112 106),(R Z5417 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3008 106),Z6547,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4030,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1438 84),Z4857,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2342,Z5683,Z2342,Z2342⟩,⟨Z3197,(R (R Z6884 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨Z709,(R Z4290 u86 86),Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5002,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z5829,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R Z7176 u18 18) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z152,Z3632,(R Z7586 u118 118),Z152⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4573,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u102 Z1905 102),Z5191,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2834 127),(R (R Z6190 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u40 Z371 40),Z3830,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u26 Z1289 26),Z4758,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5486,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3063 127),Z6691,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4074,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1481,Z4890,Z1481,Z1481⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5714,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3232 63),Z6921,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4326,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5035,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2596 49),Z5863,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,(R (R Z7199 u18 18) u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R (R Z7240 u18 18) u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4430,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1787,(R Z5083 u86 86),Z1787,Z1787⟩,⟨(R Z2672 u20 20),Z5991,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3692,Z7694,(R u1 Z211 1)⟩,⟨Z1084,Z4680,Z1084,Z1084⟩,⟨Z2019,(R Z5367 u86 86),Z2019,Z2019⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R Z6225 u18 18) u82 82) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,Z4801,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5613,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u108 Z3114 108),(R (R Z6755 u18 18) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4142,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,Z4919,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5751,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3533,(R (R (R Z7270 u18 18) u82 82) u118 118),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),Z4474,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1818,Z5143,Z1818,Z1818⟩,⟨(R u84 Z2692 84),Z6091,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R Z269 u38 38),Z3758,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1161 88),Z4714,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2050 40),(R Z5396 u86 86),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2961,Z6450,Z2961,Z2961⟩⟩,⟨⟨(R Z506 u90 90),Z3990,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1401,Z4841,Z1401,Z1401⟩,⟨(R u108 Z2288 108),Z5653,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u127 Z3163 127),Z6839,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,Z4186,Z692,Z692⟩,⟨(R (R Z1548 u86 86) u90 90),Z4963,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),Z5783,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3291 127),(R Z7126 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3593,Z7412,(R u65 Z115 65)⟩,⟨Z917,Z4538,Z917,Z917⟩,⟨Z1854,Z5178,Z1854,Z1854⟩,⟨Z2768,(R Z6164 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z331 79),Z3799,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,Z4741,Z1235,Z1235⟩,⟨Z2121,Z5444,Z2121,Z2121⟩,⟨(R u63 Z3023 63),Z6568,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z562,Z4038,Z562,Z562⟩,⟨Z1447,Z4863,Z1447,Z1447⟩,⟨Z2347,Z5694,Z2347,Z2347⟩,⟨Z3203,(R Z6899 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z714,(R Z4300 u86 86),Z714,Z714⟩,⟨Z1629,Z5010,Z1629,Z1629⟩,⟨(R u49 Z2542 49),Z5834,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R (R Z7182 u18 18) u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3639,Z7635,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4577,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u102 Z1955 102),(R Z5323 u86 86),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2846 127),(R (R Z6195 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z390,Z3848,Z390,Z390⟩,⟨(R u26 Z1295 26),Z4764,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u106 Z2181 106),Z5500,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3080,(R (R Z6714 u18 18) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u108 Z604 108),Z4084,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1491,Z4895,Z1491,Z1491⟩,⟨(R u102 Z2383 102),Z5728,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3237 63),Z6971,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4331,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5046,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z5867,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R (R Z7216 u18 18) u82 82),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R (R (R Z7246 u18 18) u82 82) u118 118),(R u65 Z25 65)⟩,⟨Z758,Z4448,Z758,Z758⟩,⟨Z1797,(R Z5087 u86 86),Z1797,Z1797⟩,⟨(R u84 Z2680 84),Z6008,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z7710 u118 118),(R u65 Z226 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4694,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2027 u104 104),(R Z5372 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2927 49),(R (R Z6230 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨Z1381,Z4809,Z1381,Z1381⟩,⟨(R u108 Z2275 108),Z5628,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3124,(R (R Z6763 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4152,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R Z4941 u86 86),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5764,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R (R Z7289 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z790 79),Z4498,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u40 Z1824 40),Z5147,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2706 49),Z6108,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3762,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1171,Z4722,Z1171,Z1171⟩,⟨(R u40 (R Z2054 u38 38) 40),(R Z5409 u86 86),(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u26 Z2978 26),Z6471,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4004,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u26 Z1410 26),Z4847,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2301,Z5662,Z2301,Z2301⟩,⟨Z3175,Z6853,Z3175,Z3175⟩⟩,⟨⟨Z696,(R Z4264 u86 86),Z696,Z696⟩,⟨(R (R Z1552 u86 86) u90 90),Z4981,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2529 113),Z5787,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),(R Z7143 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R Z7432 u118 118),(R u65 Z126 65)⟩,⟨(R u84 Z948 84),Z4546,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1867 u104 104),Z5183,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2777 u38 38),(R (R Z6172 u18 18) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,Z4747,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5454,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3045 127),Z6591,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,Z4046,Z579,Z579⟩,⟨Z1468,Z4867,Z1468,Z1468⟩,⟨Z2358,Z5703,Z2358,Z2358⟩,⟨Z3219,(R (R Z6905 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨Z718,(R Z4304 u86 86),Z718,Z718⟩,⟨Z1645,Z5017,Z1645,Z1645⟩,⟨(R u49 Z2547 49),Z5854,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R (R Z7189 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3645,Z7642,(R u84 Z177 84)⟩,⟨Z1026,Z4582,Z1026,Z1026⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5342 u86 86),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R (R Z6200 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3860,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1304 26),(R Z4784 u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2203,Z5506,Z2203,Z2203⟩,⟨(R Z3094 u44 44),(R (R Z6731 u18 18) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),Z4108,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1497,Z4899,Z1497,Z1497⟩,⟨(R u106 Z2387 106),Z5738,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3244 63),(R Z6990 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4350,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5050,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2624 113),Z5871,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R (R Z7226 u18 18) u82 82),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39569 ok39569)
