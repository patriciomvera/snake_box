import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s36832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 6789167508031340363788) (lf 57349)) (node (lf 221207) (lf 102265520767034) (lf 120960372670546) (lf 221207)) (node (lf 532543) (lf 963856087936237596) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 891789698409218060) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740061028098481635332) (lf 3293529) (lf 1044912087149379596) (lf 9740061028098481635332)) (node (lf 31338833174565) (lf 1135043458626453624) (lf 1044936276405190712) (lf 31338833174565)) (node (lf 99740291233316286277107722) (lf 981877085260431400) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323242088) (lf 12819251250) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1812111379) (lf 95668450910254) (lf 101166076067876) (lf 1812111379)) (node (lf 91277957943849737030778894) (lf 702645107706527768) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990909030104334484) (lf 1116988373153202222) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 114248065300118170422165562) (lf 1062960569982378058) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 101715094462601) (lf 963859940924637212) (lf 120957688315946) (lf 101715094462601)) (node (lf 66524816023577) (lf 954846689524023320) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832803997) (lf 981901273039798348) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 129751499767816) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3326265) (lf 6789203536828359393292) (lf 1597575)) (node (lf 4362346525) (lf 981890282822516800) (lf 8117414167024857743410) (lf 4362346525)) (node (lf 869299194305118368) (lf 864783491727196200) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15638241449) (lf 801722101760671764) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033517067) (lf 3260771) (lf 97866467393556) (lf 5033517067)) (node (lf 128105521160359) (lf 954848888546885648) (lf 945859283626115132) (lf 128105521160359)) (node (lf 12249052438445024641036) (lf 1116992771199516716) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16309182643) (lf 860288695843356722) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 116561319460880) (lf 801730901410463780) (lf 14161436819)) (node (lf 16308986035) (lf 756688305516773400) (lf 16308986035) (lf 16308986035)) (node (lf 1108003719927611542) (lf 7822284278442500816950) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672658419804) (lf 6272523563778688778248) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107389979) (lf 95668450738220) (lf 8560181056392919564330) (lf 6107389979)) (node (lf 12416524441) (lf 1116976278525575192) (lf 12416524441) (lf 12416524441)) (node (lf 942115) (lf 963886876006727764) (lf 942115) (lf 942115)) (node (lf 3326221) (lf 7453367386077380771848) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 7305757406889440149516) (lf 4630683653)) (node (lf 1368227) (lf 13087146060) (lf 909824989048946738) (lf 1368227)) (node (lf 11953868503918561476612) (lf 9297978760649094119464) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772246187) (lf 105013293514772) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957921293) (lf 3408241) (lf 8560090972305744085012) (lf 24740957921293)) (node (lf 58827831877675) (lf 136347495268368) (lf 8560280149878373056580) (lf 58827831877675)) (node (lf 120410819158163) (lf 7516815404) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 1044940129259290680) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 878307490654584856) (lf 7453376408669798318116) (lf 10268876933)) (node (lf 103366039732372) (lf 6715398552731947221016) (lf 103366039732372) (lf 103366039732372)) (node (lf 104576584825608357357961242) (lf 9298023806540972556346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548160517701820) (lf 6936642379230459625480) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537319477269) (lf 136352529055788) (lf 107764488110136) (lf 33537319477269)) (node (lf 103916399648939) (lf 819740897712635932) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 9127583752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 8707854069482969071624) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 8560181039900245147660) (lf 9597689991)) (node (lf 30239724199943) (lf 1117009268907638868) (lf 7748515317645549535288) (lf 30239724199943)) (node (lf 15637995717) (lf 92366493548584) (lf 15637995717) (lf 15637995717)) (node (lf 15906717924) (lf 1044925280483532836) (lf 15906717924) (lf 15906717924))) (node (node (lf 5301723147) (lf 3219847) (lf 7748542319452104507412) (lf 5301723147)) (node (lf 33538124898317) (lf 1116998268757737488) (lf 1062960570519355466) (lf 33538124898317)) (node (lf 64327135158293) (lf 136347495825452) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131065) (lf 909835989198389318) (lf 8121131065) (lf 8121131065))) (node (node (lf 14429659287) (lf 85766403620892) (lf 103365233573926) (lf 14429659287)) (node (lf 135801968418983) (lf 7084387477402337886232) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605901) (lf 7896161332227578953792) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023615) (lf 93467615510536) (lf 2023615) (lf 2023615))) (node (node (lf 88521223348365) (lf 878307492667850806) (lf 115461874925636) (lf 88521223348365)) (node (lf 68723839311917) (lf 7084369465202851627036) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676901) (lf 1062954524547579912) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 6567779557548658819084) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3522863) (lf 7748398199865981878284) (lf 155655)) (node (lf 1319067) (lf 981886984287633466) (lf 127558113624156) (lf 1319067)) (node (lf 1581247) (lf 1134992876326453276) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 945860934504169484) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268778631) (lf 3473755) (lf 7231862348601457147924) (lf 10268778631)) (node (lf 57728185999399) (lf 783709901133381648) (lf 7748515319844572790844) (lf 57728185999399)) (node (lf 128656485138570) (lf 9298275998224501112872) (lf 128656485138570) (lf 128656485138570)) (node (lf 1657395039200706664) (lf 13154902084) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570224147) (lf 10939105296) (lf 111061680865316) (lf 5570224147)) (node (lf 1071961176664260750) (lf 7084252369413516525592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 9150539919346505515054) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 1062964973599031378) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715631349897) (lf 89620667564060) (lf 8117369126630537445418) (lf 101715631349897)) (node (lf 12953526455) (lf 1116976278525280280) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 1117010363385823308) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 7305712368694143107080) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3506491) (lf 7748434228663000907788) (lf 1335443)) (node (lf 10805813401) (lf 1116999922857476160) (lf 7748515314347014651954) (lf 10805813401)) (node (lf 1153027620231119008) (lf 963862685005742120) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255283307) (lf 882786897200971796) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624254603) (lf 3178857) (lf 108861583835156) (lf 13624254603)) (node (lf 128104447385737) (lf 92364077334544) (lf 8707908141265799938108) (lf 128104447385737)) (node (lf 12322920488879339945998) (lf 102262098051116) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867093) (lf 945860937054306354) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980732527781374738436) (lf 10939662352) (lf 8117396144929766834212) (lf 83418980732527781374738436)) (node (lf 12416606357) (lf 756688307798474776) (lf 12416606357) (lf 12416606357)) (node (lf 8120868889) (lf 954863182198439990) (lf 8120868889) (lf 8120868889)) (node (lf 114852675792886373586534460) (lf 6936606350433440595976) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698127515) (lf 10939367468) (lf 1044928579823796266) (lf 14698127515)) (node (lf 136902151184553) (lf 6715371533333206204444) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990885) (lf 9298276022413756923988) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 882780301540491272) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 8560136003903971360780) (lf 11074084997)) (node (lf 10773096719422698307588) (lf 116559171977294) (lf 945853786067976242) (lf 10773096719422698307588)) (node (lf 15369674949) (lf 837761897184313384) (lf 15369674949) (lf 15369674949)) (node (lf 62129722712141) (lf 860285396368900132) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 81000833945388945089052676) (lf 3506545) (lf 7748461254658811691028) (lf 81000833945388945089052676)) (node (lf 90068884532266470469812234) (lf 95665028186128) (lf 1062957271984472132) (lf 90068884532266470469812234)) (node (lf 8929206032956583854226) (lf 7516831788) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 882808887433527356) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295474325) (lf 107212584894488) (lf 909817292467552292) (lf 14295474325)) (node (lf 30239992635415) (lf 7822203197156533583896) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 9298113878533520130106) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 8559955857719852957704) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 837765199141748782) (lf 120958627840056) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 85767141818396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 882780300131205128) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 6051198665889813790732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 8117477196528920117260) (lf 11208351879)) (node (lf 100617059377319) (lf 117660831318102) (lf 882806689819557944) (lf 100617059377319)) (node (lf 1908933) (lf 981877083783938088) (lf 1908933) (lf 1908933)) (node (lf 1957999) (lf 12819152934) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3416479) (lf 8117513229723985657876) (lf 11745222791)) (node (lf 59927477723173) (lf 119852807847952) (lf 8707908158857985982556) (lf 59927477723173)) (node (lf 7852433477) (lf 819750797209681966) (lf 7852433477) (lf 7852433477)) (node (lf 141303956185273) (lf 990900782491205702) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 837759151358033948) (lf 120957419880486) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 837753101091291160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995575837) (lf 9298113881832055013440) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067577) (lf 8560054936911655288840) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386137229) (lf 954863187500105782) (lf 13154287684) (lf 103914386137229)) (node (lf 11658900734477227884572) (lf 7084387479601361141788) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7449944167) (lf 666609717040283660) (lf 7449944167) (lf 7449944167)) (node (lf 3424553) (lf 7305649320498383061004) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 107761535320076) (lf 1106053)) (node (lf 1269911) (lf 105558217064483) (lf 15570206824) (lf 1269911)) (node (lf 1581121) (lf 8043735265026314502172) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044900) (lf 1044912086343999500) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11342520453) (lf 3244381) (lf 93468420816916) (lf 11342520453)) (node (lf 57727112224777) (lf 954846689523597328) (lf 882808888842813500) (lf 57727112224777)) (node (lf 42336231399437) (lf 1116988373152940076) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 13556768842) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 102265520603152) (lf 129753378816036) (lf 10134659219)) (node (lf 11289668611578869858322) (lf 9150287705672744402968) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5839052823) (lf 981880383795314734) (lf 5839052823) (lf 5839052823)) (node (lf 16846250171) (lf 1062970471157170268) (lf 16846250171) (lf 16846250171))) (node (node (lf 828746454143238280) (lf 1135014318951071772) (lf 828755797709619242) (lf 828746454143238280)) (node (lf 106115288719529) (lf 1134990677303214104) (lf 106115288719529) (lf 106115288719529)) (node (lf 17181671584) (lf 136347495825484) (lf 17181671584) (lf 17181671584)) (node (lf 3350935) (lf 8560090965708674318344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3375425) (lf 6936804511016068513804) (lf 872488965)) (node (lf 1319065) (lf 13086867532) (lf 7453376416366379712562) (lf 1319065)) (node (lf 614467) (lf 783718699239850024) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 909808494965243924) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3342697) (lf 127553281785876) (lf 13624369291)) (node (lf 1044928033423917192) (lf 92366493253648) (lf 8707755023276515573828) (lf 1044928033423917192)) (node (lf 102158438020456222141603906) (lf 954868679756480556) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316500) (lf 1044940128856637490) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046451145187332) (lf 138551552344080) (lf 7231970443788607258660) (lf 10182981046451145187332)) (node (lf 12685090981) (lf 819738698689380376) (lf 12685090981) (lf 12685090981)) (node (lf 1549304248285167640) (lf 954863184077553718) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 141304224653533) (lf 7748263089678137262088) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111115) (lf 116561319460908) (lf 107764085456946) (lf 14698111115)) (node (lf 1531963) (lf 756690504540028956) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 860264503768612872) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 7748542312855034740744) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 7453367388276404027404) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 10939662414) (lf 1044932977870307378) (lf 10773348923200854310916)) (node (lf 12027736550504854511682) (lf 7896071247040891846696) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722466349) (lf 891817740586237988) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9463480452) (lf 3228021) (lf 8707709960891962720276) (lf 9463480452)) (node (lf 837765199679471754) (lf 100060658843664) (lf 8560280150977884684358) (lf 837765199679471754)) (node (lf 5704933445) (lf 981901273039798316) (lf 5704933445) (lf 5704933445)) (node (lf 9150697582724241866934) (lf 1062952873400983612) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 981891931351760920) (lf 8707854084876131860516) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 9297942723055982067736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990912328639266970) (lf 954868679756578880) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105595) (lf 6567779555349635563528) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 963877534318641198) (lf 107764756545596) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 85769423519772) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 909801897895477256) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 6789068428839538032652) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 8117513225325939146764) (lf 13356032135)) (node (lf 100617059360903) (lf 119859854573658) (lf 909828287583830072) (lf 100617059360903)) (node (lf 127556637982856) (lf 7896161319033439420456) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449927759) (lf 860290894329774122) (lf 7449927759) (lf 7449927759))) (node (node (lf 10035172900632860393480) (lf 3359103) (lf 8707854076080038838292) (lf 10035172900632860393480)) (node (lf 11068532865973856059428) (lf 138546787237904) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 51132995510293) (lf 95662746730542) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905708339384) (lf 1044943972181205062) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 31337759285257) (lf 85767007526940) (lf 801732000922091558) (lf 31337759285257)) (node (lf 35737953558569) (lf 864774696573861912) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839492372788973043740) (lf 1135012667536048192) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034753) (lf 101164197019656) (lf 8658034753) (lf 8658034753))) (node (node (lf 6936696433977169445004) (lf 107214598438966) (lf 127556637229126) (lf 6936696433977169445004)) (node (lf 16980091067) (lf 9297996768450533867548) (lf 16980091067) (lf 16980091067)) (node (lf 7449927751) (lf 12818939916) (lf 7449927751) (lf 7449927751)) (node (lf 3309867) (lf 8560027917512914272268) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 120955675049996) (lf 1597573)) (node (lf 1564823) (lf 105564055650368) (lf 7453313365971596410930) (lf 1564823)) (node (lf 96718788228421268288241696) (lf 9150548916650155622428) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860028456) (lf 738671709124853780) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1812045835) (lf 3318163) (lf 7453250299084138692628) (lf 1812045835)) (node (lf 101716168335525) (lf 756690501989793808) (lf 7748542341442337062972) (lf 101716168335525)) (node (lf 59929625468997) (lf 100060658843692) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 15570108511) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 13086851088) (lf 7453286336677250744356) (lf 12013723795)) (node (lf 12550856883) (lf 6715371531134182948888) (lf 12550856883) (lf 12550856883)) (node (lf 135254360342726) (lf 837769591349788726) (lf 135254360342726) (lf 135254360342726)) (node (lf 68727329366109) (lf 129755190820972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 878307491728326696) (lf 8117414162626811232298) (lf 3959660571)) (node (lf 136901614297241) (lf 9298113859841822457880) (lf 136901614297241) (lf 136901614297241)) (node (lf 876647) (lf 116555749425230) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 7231970428395444469768) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 8560117989505461846028) (lf 1409392645)) (node (lf 319523) (lf 117660831105100) (lf 891810590539431986) (lf 319523)) (node (lf 1663171) (lf 819747496258879528) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 1044940126843371540) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3309933) (lf 7305712375291212873748) (lf 15944059559947)) (node (lf 1400875) (lf 105557411594256) (lf 909834884653596740) (lf 1400875)) (node (lf 120410953392339) (lf 5235114028) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 882810542673657912) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 107212584615960) (lf 8117450188125295378468) (lf 14295408787)) (node (lf 846777896962130068) (lf 954846689523761176) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 67626206978131) (lf 9298276005921082507318) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153060609606910172) (lf 630578722407284744) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15944730714125) (lf 119859854393388) (lf 127555295051826) (lf 15944730714125)) (node (lf 32439015923739) (lf 756690506821730332) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 860277697908342792) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 909801899304763400) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3244363) (lf 8707745985290935238668) (lf 1105927)) (node (lf 1368103) (lf 138551552344142) (lf 8560136028093227171896) (lf 1368103)) (node (lf 15503909063) (lf 9298023796645367906344) (lf 15503909063) (lf 15503909063)) (node (lf 110016382146554406048989228) (lf 945860936114782244) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3252619) (lf 8117450179329202356244) (lf 1171471)) (node (lf 8633913991695749628042) (lf 954865381221548048) (lf 8707809069770579001418) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 117655261069356) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122665) (lf 1044942878508122180) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838921751) (lf 1135014318682636312) (lf 93469628776486) (lf 5838921751)) (node (lf 135802102669491) (lf 7822239225953552613400) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 1116998268757835840) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 6272640657369000624136) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186389) (lf 1116999921649516590) (lf 129754989428796) (lf 103914386186389)) (node (lf 33539064438813) (lf 7895990175650529263644) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906709733) (lf 990866691188293640) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 8707529812508821061644) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541129293829) (lf 3539287) (lf 8560280119092047478796) (lf 22541129293829)) (node (lf 8486285992611741450374) (lf 136350381572208) (lf 8560280143281303289912) (lf 8486285992611741450374)) (node (lf 43435877294091) (lf 9298113868637915480104) (lf 43435877294091) (lf 43435877294091)) (node (lf 131407344877742) (lf 909832139498405930) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1224996691971784712) (lf 3473791) (lf 6789167521225479897124) (lf 1224996691971784712)) (node (lf 25841409253391) (lf 1117009263874179088) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 1116988373153185838) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 945866978798223434) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825410057) (lf 89620667285532) (lf 945847188998209574) (lf 3825410057)) (node (lf 66524279136297) (lf 864774698855563288) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 119852807864396) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050817) (lf 111059801817096) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414155484147122316) (lf 864793393975787578) (lf 120959835799626) (lf 8117414155484147122316)) (node (lf 139101174472861) (lf 9150449837458353291292) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577798375) (lf 828739303625916428) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 6936723446222775697420) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3440943) (lf 6936741460621285212172) (lf 90117)) (node (lf 221199) (lf 954870335869190202) (lf 127557442535506) (lf 221199)) (node (lf 516155) (lf 981870486714155036) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 909804095509356556) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740061028098951421958) (lf 3342681) (lf 1062926485658894348) (lf 9740061028098951421958)) (node (lf 22542605918217) (lf 702645106632753168) (lf 1062950674914705464) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 9150566937645734903848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171752) (lf 12819300408) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3422724115) (lf 107212584452112) (lf 103365099356196) (lf 3422724115)) (node (lf 96218744414351) (lf 6420169582758764707864) (lf 96218744414351) (lf 96218744414351)) (node (lf 120960574963860) (lf 1135002771931119662) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980599027) (lf 111063493148746) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520954912905) (lf 963877533110681628) (lf 127554758180906) (lf 88520954912905)) (node (lf 66524279021593) (lf 963853888912982040) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 116555749425228) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 9127755784) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3359035) (lf 6936777489418304241676) (lf 1204363)) (node (lf 2214797329) (lf 981891934036115520) (lf 8560136024794692288562) (lf 2214797329)) (node (lf 1153027620231151800) (lf 92364077367336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16712016041) (lf 860285395295158292) (lf 16712016041) (lf 16712016041))) (node (node (lf 9597722763) (lf 3309923) (lf 101165002326036) (lf 9597722763)) (node (lf 128104447402121) (lf 1116978477548142608) (lf 8560280145480326545468) (lf 128104447402121)) (node (lf 12249124496039062568972) (lf 864793387331960876) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1126035163082014898) (lf 891817741525762098) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1220629) (lf 117660831105040) (lf 6936804524210208047140) (lf 1220629)) (node (lf 8929061901273685835922) (lf 7822176175558769311768) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120885333) (lf 864791191529979958) (lf 8120885333) (lf 8120885333)) (node (lf 114852675792889672658419772) (lf 76974940848136) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 100066497314860) (lf 891806192492920874) (lf 10537361555)) (node (lf 16711622825) (lf 1134990677303492632) (lf 16711622825) (lf 16711622825)) (node (lf 106994141370981130044981282) (lf 981901274516242516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 7748515291257270468616) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 7453331359479384997900) (lf 4630814725)) (node (lf 1400995) (lf 136352529055820) (lf 8117513246216660074546) (lf 1400995)) (node (lf 11953940561512599404548) (lf 7084387486198430908456) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9224444023324234301610) (lf 747687704472633380) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42333143965709) (lf 3441009) (lf 801722105317441556) (lf 42333143965709)) (node (lf 32438747488267) (lf 138546786959376) (lf 990899677946413124) (lf 32438747488267)) (node (lf 8929206034056162730178) (lf 136347495530540) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 1062954527768805432) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295441557) (lf 83567984271384) (lf 8560181053094384680996) (lf 14295441557)) (node (lf 103366442385556) (lf 6862972505321892069400) (lf 103366442385556) (lf 103366442385556)) (node (lf 104576584825608357357895706) (lf 954865381221695546) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060608667254972) (lf 7231790284410349322248) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 33537050976269) (lf 138549404860460) (lf 108863999754296) (lf 33537050976269)) (node (lf 138001394393259) (lf 837755296490553372) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 860285394489851912) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 8707908112678497615880) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 8707754992490189996044) (lf 10134560903)) (node (lf 56628540203047) (lf 1135023667417153620) (lf 8117450199120411656248) (lf 56628540203047)) (node (lf 1908935) (lf 1116985074618302504) (lf 1908935) (lf 1908935)) (node (lf 16913375466) (lf 1062954526426628132) (lf 16913375466) (lf 16913375466))) (node (node (lf 5301723143) (lf 3342715) (lf 8117477200926966628372) (lf 5301723143)) (node (lf 59927477723179) (lf 1135012667535654928) (lf 8560280157574954451026) (lf 59927477723179)) (node (lf 6241820741) (lf 138546787516460) (lf 6241820741) (lf 6241820741)) (node (lf 8121032761) (lf 909835982755938374) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159251) (lf 107212853051420) (lf 107763280150566) (lf 12282159251)) (node (lf 135801968418967) (lf 837753098675372056) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398229021) (lf 8043735284817523802176) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958079) (lf 6567806576947399835656) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 100066497495094) (lf 120959433146436) (lf 121506840682645)) (node (lf 68723839311901) (lf 819740899189112860) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369543845) (lf 1062924286098661384) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 6789140486433576091660) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 97865930522636) (lf 155659)) (node (lf 1319063) (lf 102265521045562) (lf 129757136912476) (lf 1319063)) (node (lf 1564859) (lf 954848888547295260) (lf 1564859) (lf 1564859)) (node (lf 66527500754985) (lf 945832893937762316) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11342520455) (lf 3490139) (lf 8560027921910960783380) (lf 11342520455)) (node (lf 57727112241161) (lf 819738698689216528) (lf 8117450201319434911804) (lf 57727112241161)) (node (lf 1053962173196812426) (lf 864786790262095916) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 13154115652) (lf 1990771) (lf 1990771))) (node (node (lf 5570256915) (lf 13086588944) (lf 115459727441956) (lf 5570256915)) (node (lf 1071961176664227982) (lf 702645109854011416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839151175) (lf 9298113871936450363438) (lf 5839151175) (lf 5839151175)) (node (lf 16846315739) (lf 1062964968028889170) (lf 16846315739) (lf 16846315739))) (node (node (lf 6789122479188201341064) (lf 107212853608476) (lf 8560090984400371990570) (lf 6789122479188201341064)) (node (lf 12416639145) (lf 1134990677303197720) (lf 12416639145) (lf 12416639145)) (node (lf 778319) (lf 1135024762163740748) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 7453286321284087955464) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3178813) (lf 8117369110137863028748) (lf 1597587)) (node (lf 12953329821) (lf 1135012670153392192) (lf 8560172053591711318066) (lf 12953329821)) (node (lf 1597507) (lf 92366493286440) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 891817739512496148) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3211625) (lf 111060607123476) (lf 11476787339)) (node (lf 128105521160329) (lf 954855485616750608) (lf 1044938475428446268) (lf 128105521160329)) (node (lf 12322920488879339913230) (lf 1116994970222805036) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 112434676557187077582389332) (lf 945853784658690098) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981046451145187346) (lf 13087146000) (lf 8560118002699601379364) (lf 10182981046451145187346)) (node (lf 12685041829) (lf 9150341748868272947224) (lf 12685041829) (lf 12685041829)) (node (lf 189124053745748) (lf 963870381587398710) (lf 189124053745748) (lf 189124053745748)) (node (lf 139105067180253) (lf 7231754255613330292744) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627475) (lf 13086851116) (lf 1062942978333311018) (lf 12550627475)) (node (lf 136902151184537) (lf 6862945485923151052828) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876163) (lf 9150566962934502342742) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 7453376393276635529224) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 8707709956493916209164) (lf 13221568645)) (node (lf 10773348923201055662114) (lf 116561319460942) (lf 8560280139982768406578) (lf 10773348923201055662114)) (node (lf 14295801989) (lf 9297996775047603634216) (lf 14295801989) (lf 14295801989)) (node (lf 68726792478797) (lf 828752497765449764) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81000834017453136196747268) (lf 3539313) (lf 8560117993903508357140) (lf 81000834017453136196747268)) (node (lf 102816082649227) (lf 1116988373152940048) (lf 8707773038774536716358) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 136347495546924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 891817742196850748) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822122132367603810436) (lf 954870333587488792) (lf 8560235096289913225252) (lf 7822122132367603810436)) (node (lf 65424633258023) (lf 7895990173451506008088) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 9150566947541339553850) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007727) (lf 8707529810309797806088) (lf 1007727) (lf 1007727))) (node (node (lf 85835946946058649289785356) (lf 95668450983982) (lf 127555697705016) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 954848888547016732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 891817738707189768) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 6272559594774731063308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 8560199054298754662412) (lf 13355835527)) (node (lf 127005338443943) (lf 1117010368419266646) (lf 8560181064089500958776) (lf 127005338443943)) (node (lf 1613961) (lf 92366493564968) (lf 1613961) (lf 1613961)) (node (lf 7584211051) (lf 12819185706) (lf 7584211051) (lf 7584211051))) (node (node (lf 95667109314694) (lf 3473789) (lf 8560235087493820203028) (lf 95667109314694)) (node (lf 59926403915789) (lf 7516815376) (lf 1044956067614490716) (lf 59926403915789)) (node (lf 5704818709) (lf 7822257252446690033710) (lf 5704818709) (lf 5704818709)) (node (lf 140754200477928) (lf 990900776048754758) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14429905047) (lf 878304192388087836) (lf 127554489745446) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 9150422813661565763608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 9150548936441364922432) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 8707628889501600137224) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572181645) (lf 954870335600754742) (lf 111063962566726) (lf 121506572181645)) (node (lf 12953559227) (lf 837755297698627612) (lf 12953559227) (lf 12953559227)) (node (lf 7986815079) (lf 860277698176778252) (lf 7986815079) (lf 7986815079)) (node (lf 3162411) (lf 7453223273088327909388) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3326259) (lf 108861046964236) (lf 1138821)) (node (lf 1269903) (lf 105564055633984) (lf 15838642284) (lf 1269903)) (node (lf 35738222010401) (lf 954848890426392604) (lf 35738222010401) (lf 35738222010401)) (node (lf 13282160193960349040680) (lf 1062926485121916940) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11342651529) (lf 3277149) (lf 6567806583544469602324) (lf 11342651529)) (node (lf 57728185999369) (lf 83570400100368) (lf 7453376421863937851452) (lf 57728185999369)) (node (lf 59929625469003) (lf 1135002771930857516) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 14094426194) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 105564055535632) (lf 11006804004) (lf 10403094675)) (node (lf 11289920815357227327522) (lf 9297861658262689251352) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7986667543) (lf 1116988373153480750) (lf 7986667543) (lf 7986667543)) (node (lf 16846119099) (lf 1062970465587028060) (lf 16846119099) (lf 16846119099))) (node (node (lf 828750302635278472) (lf 92361929850915) (lf 7231970447087142141994) (lf 828750302635278472)) (node (lf 106115288719513) (lf 8043735262827291246616) (lf 106115288719513) (lf 106115288719513)) (node (lf 843877) (lf 138546787516492) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 8707664918298619166728) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 7231952416195958210572) (lf 1409359877)) (node (lf 1581217) (lf 116559171977292) (lf 7748524321546269409330) (lf 1581217)) (node (lf 680003) (lf 7822203205952626606120) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 945860935041040404) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3178861) (lf 129752305074196) (lf 13624500363)) (node (lf 8560118005452542083208) (lf 1116985074618007568) (lf 891820486144081988) (lf 8560118005452542083208)) (node (lf 102157552558725185994768402) (lf 105560632983596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724936101522781798484) (lf 1062954527366152242) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 86321931657363) (lf 734172511369134104) (lf 7453331372673524531236) (lf 86321931657363)) (node (lf 12685090965) (lf 837753097467297816) (lf 12685090965) (lf 12685090965)) (node (lf 189124053745688) (lf 9150539923744552026166) (lf 189124053745688) (lf 189124053745688)) (node (lf 141304224653501) (lf 8117197971152999383048) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698373275) (lf 117658683621420) (lf 111062620389426) (lf 14698373275)) (node (lf 33539064487979) (lf 7822176177757792567324) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 630578720997998600) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 8117477194329896861704) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 7748515293456293724172) (lf 11074183301)) (node (lf 11342749829) (lf 13087146062) (lf 7231970454783723536440) (lf 11342749829)) (node (lf 12027664488512300269574) (lf 8043645199630836695080) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68726792233005) (lf 891802892548751396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10470137994) (lf 3277173) (lf 846758101591228436) (lf 10470137994)) (node (lf 1053944579064422562) (lf 954863182198259728) (lf 1044943972986585158) (lf 1053944579064422562)) (node (lf 7852433491) (lf 116555749425196) (lf 7852433491) (lf 7852433491)) (node (lf 2039929) (lf 891820484734795844) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 89620399128600) (lf 8707908128071660404772) (lf 3691175955)) (node (lf 93696104730988573316399126) (lf 6863008534118911098904) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126020867820241050) (lf 963875879145537600) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105591) (lf 7231862342004387381256) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663780156267462668) (lf 981880387217866798) (lf 111063291478076) (lf 85837127663780156267462668)) (node (lf 35738222026797) (lf 1116978477548273692) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 945860934235734024) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 7231790286609372577804) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3293523) (lf 8560235083095773691916) (lf 1122313)) (node (lf 127005338427527) (lf 1117012567442522202) (lf 8117513249515194957880) (lf 127005338427527)) (node (lf 1663051) (lf 8043735271623384268840) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 882798991828877354) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 91270471270436) (lf 10035172900632860393480)) (node (lf 11068532865973856059404) (lf 963886874261880848) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672045589) (lf 954858784151928878) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315186360) (lf 1062958376529264710) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677893641) (lf 89620667269148) (lf 7231970444888118886438) (lf 1677893641)) (node (lf 35737953558553) (lf 7822284261949826400280) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853205) (lf 9298276011418640646208) (lf 14832853205) (lf 14832853205)) (node (lf 8657969217) (lf 103363220307976) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 1116999922186387510) (lf 129755660517446) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 864776895462899740) (lf 139100906021021) (lf 139100906021021)) (node (lf 6912794663) (lf 9396019212) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 8707601870102859120652) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3522871) (lf 127552744914956) (lf 1138823)) (node (lf 855771900466610318) (lf 107215269249088) (lf 8117396152626348228658) (lf 855771900466610318)) (node (lf 11806492703664705601568) (lf 9298275991627431346204) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016103) (lf 860280997248581652) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885787659) (lf 3514795) (lf 7748398204264028389396) (lf 2885787659)) (node (lf 92919941079177) (lf 85764859985936) (lf 8560199080687033729084) (lf 92919941079177)) (node (lf 51132458639373) (lf 954863182198259756) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 15839256684) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 10939383824) (lf 7748434241857140441124) (lf 14161207443)) (node (lf 12282388627) (lf 6862945483724127797272) (lf 12282388627) (lf 12282388627)) (node (lf 118211594469526) (lf 7822257256844736544822) (lf 118211594469526) (lf 118211594469526)) (node (lf 68727329366077) (lf 5460866824533992112136) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 92369916100648) (lf 8560136020396645777450) (lf 6107144219)) (node (lf 12953526441) (lf 9150548914451132366872) (lf 12953526441) (lf 12953526441)) (node (lf 942183) (lf 1117009263874179150) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 8117414143935113560072) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 8707691942095406694412) (lf 2483134469)) (node (lf 352291) (lf 119857706909772) (lf 7748542335944778924082) (lf 352291)) (node (lf 1728707) (lf 7822239234749645635624) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 1044916484390510612) (lf 16040943819) (lf 16040943819))) (node (node (lf 42332338626571) (lf 3342701) (lf 7453286327881157722132) (lf 42332338626571)) (node (lf 32438747504683) (lf 5100634128) (lf 8117513256112264724548) (lf 32438747504683)) (node (lf 133605092925651) (lf 116553870311468) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 891817741928415288) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657349) (lf 878301993096364056) (lf 8560172045895129923620) (lf 86321931657349)) (node (lf 103366442500260) (lf 83570400264216) (lf 103366442500260) (lf 103366442500260)) (node (lf 67626072694811) (lf 864793388137316410) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606910140) (lf 6051198663690790535176) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 33537051025429) (lf 10939662380) (lf 129754318340146) (lf 33537051025429)) (node (lf 67623924949035) (lf 9150341751067296202780) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 860280996443275272) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 8707809033486695284744) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 882782500563746828) (lf 2617319431)) (node (lf 30239724216359) (lf 963886881576763476) (lf 8707709980683172020280) (lf 30239724216359)) (node (lf 14430036103) (lf 92364211847208) (lf 14430036103) (lf 14430036103)) (node (lf 110016824868412175078228012) (lf 945846088077295652) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1140973579) (lf 3424633) (lf 8560172037099036901396) (lf 1140973579)) (node (lf 33538124898341) (lf 1116994970222805008) (lf 945866980207509578) (lf 33538124898341)) (node (lf 51132995624981) (lf 1117010363385823276) (lf 51132995624981) (lf 51132995624981)) (node (lf 8658034805) (lf 1044942872669577284) (lf 8658034805) (lf 8658034805))) (node (node (lf 10268893331) (lf 756694358065217564) (lf 6936741474914936373286) (lf 10268893331)) (node (lf 101717107859607) (lf 819738702581776408) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294605) (lf 1135012667535753280) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056431) (lf 91268592222216) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 1135002774548742190) (lf 12617416764) (lf 121506572230805)) (node (lf 68723570860077) (lf 783712104586002460) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241477) (lf 1044909887320481800) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 6125057699778824273932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3178841) (lf 8707854071681992327180) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 136352529055856) (lf 8707854095871248138296) (lf 8486322021408760414342)) (node (lf 99740291233317385855918146) (lf 8043744278822639026216) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 62129856946281) (lf 945860936517435434) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971768328) (lf 3506559) (lf 6936741473815424745508) (lf 1224996691971768328)) (node (lf 61026049810471) (lf 1135023662652096528) (lf 61026049810471) (lf 61026049810471)) (node (lf 117112149942421) (lf 1135002771931103278) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615675) (lf 990902975072010314) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 107212853329948) (lf 101166478721066) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 9150449835259330035736) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 136347495546956) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105593) (lf 115457848393736) (lf 2105593) (lf 2105593))) (node (node (lf 8117414157133615890572) (lf 878307492936286266) (lf 127556905664586) (lf 8117414157133615890572)) (node (lf 16980091037) (lf 9298023790048298139676) (lf 16980091037) (lf 16980091037)) (node (lf 15638257831) (lf 846753702135431180) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 8560036924712169029644) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 7231889365801174908940) (lf 155653)) (node (lf 188431) (lf 963872585778118714) (lf 129756465823826) (lf 188431)) (node (lf 516151) (lf 85769423781916) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 909832137485139980) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740061028098951421956) (lf 3359067) (lf 90169885884436) (lf 9740061028098951421956)) (node (lf 57727112241189) (lf 756688302966505488) (lf 7305793462074738245692) (lf 57727112241189)) (node (lf 128657491845314) (lf 1116985074618597416) (lf 128657491845314) (lf 128657491845314)) (node (lf 1657395039200723052) (lf 12819333180) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570207763) (lf 89620666875920) (lf 107763145932836) (lf 5570207763)) (node (lf 855780147877691534) (lf 6715317487938654404632) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112082825364) (lf 8043735274921919152174) (lf 117112082825364) (lf 117112082825364)) (node (lf 16980599019) (lf 1044950575089516626) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715631349909) (lf 981874339434151964) (lf 129753781469226) (lf 101715631349909)) (node (lf 11511308769138242404376) (lf 981868287690899480) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1135028616763703452) (lf 1117009263874179148) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195139) (lf 6936777487219280986120) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3391803) (lf 7231925394598193938444) (lf 1335435)) (node (lf 4362346521) (lf 105564055928896) (lf 8707709977384637136946) (lf 4362346521)) (node (lf 9445602264933595545760) (lf 92364211585064) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117020816129425576) (lf 801722103908155412) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10403029131) (lf 3342691) (lf 103364025614356) (lf 10403029131)) (node (lf 101716168319113) (lf 92361929850896) (lf 8707854098070271393852) (lf 101716168319113)) (node (lf 61028197556295) (lf 102259682132012) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867123) (lf 909832140035276850) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46731190542357) (lf 119857706909712) (lf 7231952429390097743908) (lf 46731190542357)) (node (lf 12685090995) (lf 7895963151853741735960) (lf 12685090995) (lf 12685090995)) (node (lf 5839167513) (lf 9150449851752004452406) (lf 5839167513) (lf 5839167513)) (node (lf 114852675792889672658288700) (lf 6567671468958578475016) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 102265520603180) (lf 945849388021465130) (lf 10537361547)) (node (lf 16711622809) (lf 9298275989428408090648) (lf 16711622809) (lf 16711622809)) (node (lf 1892581) (lf 1117009263874408532) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 8117450172732132589576) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 7748479264659274694668) (lf 9463472261)) (node (lf 1466531) (lf 138549404860492) (lf 8560235103986494619698) (lf 1466531)) (node (lf 11953940565910645915652) (lf 837761894768394280) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 860280998322323492) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 3457393) (lf 6936804515414115024916) (lf 42334217707533)) (node (lf 90068884532267570048622626) (lf 954858784151683088) (lf 8707908145663846449220) (lf 90068884532267570048622626)) (node (lf 8043744303020015894674) (lf 138546787221548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 1062950674377728056) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 89620398833688) (lf 8117477209723059650596) (lf 10537312389)) (node (lf 1499191) (lf 7084333434206809341976) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 954865383100809274) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 7748299118475156291592) (lf 1056891) (lf 1056891))) (node (node (lf 51129237020685) (lf 138551552344108) (lf 111063023042616) (lf 51129237020685)) (node (lf 138001260109995) (lf 864776894657429532) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 860288693024784392) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 1044909888126124040) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 891789699818504204) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 981902379597906006) (lf 8560172056890246201400) (lf 88859811084653856798556166)) (node (lf 1630345) (lf 1134999473396219944) (lf 1630345) (lf 1630345)) (node (lf 138554371817700) (lf 1062939679261450276) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301985295) (lf 3375485) (lf 8560199058696801173524) (lf 5301985295)) (node (lf 59926403964941) (lf 116553870311440) (lf 990907374527807570) (lf 59926403964941)) (node (lf 7852499029) (lf 1135043453861691436) (lf 7852499029) (lf 7852499029)) (node (lf 113643749955258445950943288) (lf 945864786217418822) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 819744752848519196) (lf 108862791794726) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 7822257240352062128152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 954868681635692608) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058960071049406) (lf 7231889363602151653384) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 103914654638221) (lf 107214598144054) (lf 127556503011396) (lf 103914654638221)) (node (lf 68723570745373) (lf 7822239228152575868956) (lf 68723570745373) (lf 68723570745373)) (node (lf 1062977070777794724) (lf 105012488208392) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3162407) (lf 6936714439023520940044) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3227955) (lf 101164465455116) (lf 286739)) (node (lf 1319055) (lf 1116999922454822970) (lf 14764900444) (lf 1319055)) (node (lf 1564855) (lf 1116978477548552220) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 990868890211549196) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 92919001325701) (lf 3539291) (lf 91269397528596) (lf 92919001325701)) (node (lf 31338833158153) (lf 864774695634010128) (lf 8560172059089269456956) (lf 31338833158153)) (node (lf 51132458688581) (lf 95662612267052) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986913395) (lf 13289119814) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570453523) (lf 107214061027344) (lf 120957285662756) (lf 5570453523)) (node (lf 8781505959233624260750) (lf 7822122132363240767512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7986667603) (lf 963865985285799982) (lf 7986667603) (lf 7986667603)) (node (lf 16846315707) (lf 115461539659858) (lf 16846315707) (lf 16846315707))) (node (node (lf 720660063086346376) (lf 1116999920441557020) (lf 6936804527508742930474) (lf 720660063086346376)) (node (lf 12416639129) (lf 954846689524039704) (lf 12416639129) (lf 12416639129)) (node (lf 2105565) (lf 119854284357708) (lf 2105565) (lf 2105565)) (node (lf 3293443) (lf 7748434226463977652232) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 8560090967907697573900) (lf 7158066364012550996100)) (node (lf 1319069) (lf 1135014321366990912) (lf 8707746006181656166450) (lf 1319069)) (node (lf 565315) (lf 1116985074618040360) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 891794096455729172) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3260777) (lf 115458653700116) (lf 13624270987)) (node (lf 828755251310133384) (lf 963862685005709328) (lf 1062952873937961020) (lf 828755251310133384)) (node (lf 1728595) (lf 1135009369000722476) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 990896933328093234) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981044251920580612) (lf 136352529055760) (lf 8707691955289546227748) (lf 10182981044251920580612)) (node (lf 12685041813) (lf 9297915701458217795608) (lf 12685041813) (lf 12685041813)) (node (lf 189121772027928) (lf 1116992771199696950) (lf 189121772027928) (lf 189121772027928)) (node (lf 139105067180221) (lf 7305541231908302716936) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698111123) (lf 10939383852) (lf 101167015591986) (lf 14698111123)) (node (lf 136901614182553) (lf 7084306414808068325404) (lf 136901614182553) (lf 136901614182553)) (node (lf 1876131) (lf 1135043453861691504) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 8707754990291166740488) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 846753703544717324) (lf 10000375941)) (node (lf 88255274378863047984037892) (lf 117658683621454) (lf 990889782341763122) (lf 88255274378863047984037892)) (node (lf 1026937276495052932) (lf 864783492532666408) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930637) (lf 882810541331480612) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 85771370446980) (lf 3178869) (lf 828743703081713684) (lf 85771370446980)) (node (lf 129205167055019) (lf 1135002771930857488) (lf 909835984165224518) (lf 129205167055019)) (node (lf 1744981) (lf 138546787237932) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 1044940129527726140) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 963859940656201752) (lf 945846089486581796) (lf 1237015)) (node (lf 65424633159703) (lf 783709905562746904) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733373595) (lf 9298276008120105762874) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 666607519426314248) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 107214061273134) (lf 129754720993336) (lf 85837127537679366701088780)) (node (lf 9224227824150619963546) (lf 963856087935975452) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 891787499385962504) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 81373255860236) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 8707773006888699510796) (lf 11208417415)) (node (lf 100616656707719) (lf 1135024766928781398) (lf 8117477220718175928376) (lf 100616656707719)) (node (lf 15637979273) (lf 1116985074618318888) (lf 15637979273) (lf 15637979273)) (node (lf 7584211023) (lf 860285396771553322) (lf 7584211023) (lf 7584211023))) (node (node (lf 9346855575561) (lf 3506557) (lf 8707809040083765051412) (lf 9346855575561)) (node (lf 59927477723149) (lf 136347495530512) (lf 1062970466124005468) (lf 59927477723149)) (node (lf 7852433429) (lf 864786791067549742) (lf 7852433429) (lf 7852433429)) (node (lf 1153058410315186360) (lf 1044943972181000255) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7896026202252887867526) (lf 864780749122306076) (lf 129753513033766) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 9297996766251510611992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 9298140903429819285568) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 765686711228645384) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730837) (lf 963877534855512118) (lf 115462009143366) (lf 121508719730837)) (node (lf 139101174472891) (lf 7822257242551085383708) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274567) (lf 738667311078342668) (lf 7047274567) (lf 7047274567)) (node (lf 3244331) (lf 7748371178268217606156) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 111060070252556) (lf 1204357)) (node (lf 1564827) (lf 105558217089088) (lf 7231952437086679138354) (lf 1564827)) (node (lf 11806208975238779568160) (lf 9150539909450900865052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196222757368004648) (lf 105012756643852) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 756688309476966532) (lf 3293533) (lf 7231889370199221420052) (lf 756688309476966532)) (node (lf 10920940896786378440712) (lf 1116976278524854288) (lf 8560181066288524214332) (lf 10920940896786378440712)) (node (lf 51132458688525) (lf 837769590141796396) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255332435) (lf 14765514844) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013707411) (lf 107215269134352) (lf 6789203550022498926628) (lf 12013707411)) (node (lf 11289920813158002606098) (lf 756688303235072024) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103367511432038389123694614) (lf 1135002771931398190) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 1062977062656868447) (lf 2072701) (lf 2072701))) (node (node (lf 828750302635262088) (lf 92369915838504) (lf 7305757423382114566186) (lf 828750302635262088)) (node (lf 101717107875993) (lf 954846691403137048) (lf 101717107875993) (lf 101717107875993)) (node (lf 942181) (lf 1135043453861691468) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 801715508247674888) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 7453313345080875483148) (lf 2483101701)) (node (lf 1335331) (lf 116561319460940) (lf 8117459203021131530290) (lf 1335331)) (node (lf 1614019) (lf 9150368779262130241576) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 945837291984273428) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3244397) (lf 9933062164) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 1134999473395925008) (lf 7748542345840383574084) (lf 1044936279962468488)) (node (lf 102158438002440724053245970) (lf 1116998268757737516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250566740) (lf 105015306780722) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876947) (lf 878287699444989976) (lf 8707709969688055742500) (lf 10268876947)) (node (lf 12416491669) (lf 864774695634173976) (lf 12416491669) (lf 12416491669)) (node (lf 189124053729304) (lf 9298113876334496874550) (lf 189124053729304) (lf 189124053729304)) (node (lf 141304224522429) (lf 8559919828922833928200) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8043618171440365453450) (lf 117660831105068) (lf 115460666966066) (lf 8043618171440365453450)) (node (lf 67624059232307) (lf 7895963154052764991516) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892515) (lf 860268901815189512) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 8560199052099731406856) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 8117450174931155845132) (lf 13221666949)) (node (lf 15369314469) (lf 136352529055822) (lf 7453331383668640809016) (lf 15369314469)) (node (lf 12027736546106338197510) (lf 864783494948585512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110016824881924623630630988) (lf 909832139095752740) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 85771370446980) (lf 3309941) (lf 7453367392674450538516) (lf 85771370446980)) (node (lf 1053937981793255562) (lf 1116992771199516688) (lf 1062958371496099910) (lf 1053937981793255562)) (node (lf 5704933397) (lf 1117009263874179116) (lf 5704933397) (lf 5704933397)) (node (lf 66528440393833) (lf 909834883244310596) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838659603) (lf 107212585173016) (lf 1044925281288912932) (lf 5838659603)) (node (lf 101717107957927) (lf 7084369463003828371480) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820175514) (lf 981890277923455040) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2105583) (lf 7453223270889304653832) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736230924) (lf 981891932828155950) (lf 120958896275516) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 1134992876326191132) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 945830694914506760) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 7453151215494289850380) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3342675) (lf 8707809035685718540300) (lf 13745036271623)) (node (lf 6715398561535624495238) (lf 1135026963804553306) (lf 8560235107285029503032) (lf 6715398561535624495238)) (node (lf 50033081294923) (lf 954855487496159272) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 891817740988891178) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224988445433233416) (lf 3408255) (lf 6936723459416915230756) (lf 1224988445433233416)) (node (lf 11068532865973856010252) (lf 981901273039798288) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327135043605) (lf 963865983540887598) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754200363192) (lf 1062958370959122502) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 3825410069) (lf 85767007789084) (lf 7305757421183091310630) (lf 3825410069)) (node (lf 66524816023607) (lf 7896071238244798824472) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 116553870327884) (lf 16980353243) (lf 16980353243)) (node (lf 17249050873) (lf 107761266884616) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939732) (lf 1135007172595253302) (lf 13288505414) (lf 8117414157133615939732)) (node (lf 12953559197) (lf 7822284264148849655836) (lf 12953559197) (lf 12953559197)) (node (lf 108203214782563847118569510) (lf 860285394758287372) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3375405) (lf 738667312487628812) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 129751768203276) (lf 1204359)) (node (lf 2214830105) (lf 954870336271843392) (lf 8560118010396182773810) (lf 2214830105)) (node (lf 11806492703664705568800) (lf 783718697226567720) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257833) (lf 765693306889125908) (lf 15638257833) (lf 15638257833))) (node (node (lf 5033271307) (lf 3162467) (lf 8117333085738890510356) (lf 5033271307)) (node (lf 128104447402149) (lf 864776894657298448) (lf 8707773033276978577468) (lf 128104447402149)) (node (lf 59928551661581) (lf 963870381587218476) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 1564788) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 13086867472) (lf 8117369123332002562084) (lf 12013756563)) (node (lf 16308953267) (lf 7084306412609045069848) (lf 16308953267) (lf 16308953267)) (node (lf 135254360342678) (lf 9297996782744185028662) (lf 135254360342678) (lf 135254360342678)) (node (lf 68727329235005) (lf 6051162634893771505672) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959644179) (lf 107213658619944) (lf 8707709972986590625834) (lf 3959644179)) (node (lf 12953526425) (lf 9150566928849641881624) (lf 12953526425) (lf 12953526425)) (node (lf 942187) (lf 1135023662652096590) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 8560136001704948105224) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 828739305035202572) (lf 4630618117)) (node (lf 417827) (lf 119859854393420) (lf 8117477217419641045042) (lf 417827)) (node (lf 1613893) (lf 819747498674798632) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 1062954525352886292) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143932939) (lf 3285391) (lf 7748434233061047418900) (lf 42333143932939)) (node (lf 25841543503883) (lf 116553870049296) (lf 8707809066472044118084) (lf 25841543503883)) (node (lf 118211795902611) (lf 117653516156972) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986667575) (lf 891813887665029176) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537345173) (lf 837759151089598488) (lf 8707745998485074772004) (lf 10537345173)) (node (lf 103366442500244) (lf 1116976278525018136) (lf 103366442500244) (lf 103366442500244)) (node (lf 104576584825608357357961290) (lf 7822284280641524072506) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606779068) (lf 81372987424776) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569883) (lf 13087146028) (lf 11946328114) (lf 51131384569883)) (node (lf 94905178124558541550665754) (lf 9297915703657241051164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 9127321608) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 945830696323792904) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 7453376395475658784780) (lf 4764803079)) (node (lf 30239321546759) (lf 981901280086278228) (lf 846777892800528440) (lf 30239321546759)) (node (lf 1035945575395639430) (lf 954855485617045544) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554371817700) (lf 990882084351082532) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3154255887) (lf 3449251) (lf 8707745989688981749780) (lf 3154255887)) (node (lf 24741897609229) (lf 105558217064464) (lf 8560280153176907939914) (lf 24741897609229)) (node (lf 64327135158341) (lf 1135024762163740716) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131113) (lf 1062957271447494724) (lf 8121131113) (lf 8121131113))) (node (node (lf 10268893319) (lf 878294296783290396) (lf 97867675353126) (lf 10268893319)) (node (lf 135802102669479) (lf 9150404799263056248856) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 954868679756595264) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056383) (lf 6567788562548890320904) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186381) (lf 1135014320159031342) (lf 108864805060676) (lf 103914386186381)) (node (lf 68723570860061) (lf 9150368772665060474908) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241445) (lf 1044940126038065160) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 6272631652368769122316) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9739988966106397196292) (lf 3211609) (lf 990868891620835340) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 138549404860528) (lf 990893080876646456) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 963862686750916648) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 70926084186217) (lf 1044940128319766570) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 3539327) (lf 7231889378995314442276) (lf 1204243)) (node (lf 11142328850567594852366) (lf 138546787516432) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510330671253) (lf 954858784151945262) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255332443) (lf 1044946171204460618) (lf 8255332443) (lf 8255332443))) (node (node (lf 84122774184073) (lf 954852741669879836) (lf 103365502009386) (lf 84122774184073)) (node (lf 35737953443865) (lf 9298023787849274884120) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766813) (lf 138546787237964) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018049) (lf 120955406614536) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 102265520750650) (lf 129755928952906) (lf 270363)) (node (lf 1135012671898730652) (lf 85767142080540) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040911047) (lf 882782499154460684) (lf 16040911047) (lf 16040911047)) (node (lf 3522861) (lf 8707610877302113878028) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 286725) (lf 3506479) (lf 7305676342096147333132) (lf 286725)) (node (lf 86441664369572614215221262) (lf 963877535123947578) (lf 14093811794) (lf 86441664369572614215221262)) (node (lf 516143) (lf 1116978477548535836) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 909804096918732812) (lf 1908841) (lf 1908841))) (node (node (lf 92919001325703) (lf 3391835) (lf 6567779561946705330196) (lf 92919001325703)) (node (lf 31338833174537) (lf 83565836697616) (lf 7453367414664683094076) (lf 31338833174537)) (node (lf 119860392116362) (lf 1134999473396514856) (lf 119860392116362) (lf 119860392116362)) (node (lf 1657395039200723048) (lf 12617244732) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422740499) (lf 107212852920336) (lf 108862657576996) (lf 3422740499)) (node (lf 1071961176664260774) (lf 6862891440528599253016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120960574849172) (lf 954858786031042606) (lf 120960574849172) (lf 120960574849172)) (node (lf 16980599003) (lf 1044950569250971730) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715094446217) (lf 981891931620196380) (lf 11409457194) (lf 101715094446217)) (node (lf 11511308765289750265880) (lf 83570400526360) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 778331) (lf 1135023662652096588) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 7231925392399170682888) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 3473723) (lf 7305712370893166362636) (lf 1597579)) (node (lf 4362346513) (lf 107215269527616) (lf 7305793456577180106802) (lf 4362346513)) (node (lf 1153027620231151776) (lf 954855485616783400) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925227) (lf 860288693830090772) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3457383) (lf 107762072190996) (lf 11476770955)) (node (lf 128105521160357) (lf 864783491727163408) (lf 990895279899902012) (lf 128105521160357)) (node (lf 12322848423038629232654) (lf 954865381221548076) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 66528306159701) (lf 945853783786119218) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10182728842672787832836) (lf 119859854393360) (lf 7453313358275015016484) (lf 10182728842672787832836)) (node (lf 12416606373) (lf 8043537104443686584344) (lf 12416606373) (lf 12416606373)) (node (lf 8120885273) (lf 9298023804341949300790) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672121417788) (lf 6789032397843495747592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 105564055535660) (lf 990885384295252010) (lf 12550643867)) (node (lf 106115288604825) (lf 756690502258327580) (lf 106115288604825) (lf 106115288604825)) (node (lf 1925349) (lf 1135023662652325972) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 8707745983091911983112) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 8117414146134136815628) (lf 10000343173)) (node (lf 1351717) (lf 138551552344140) (lf 8707809056576439468082) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 7822257249148155150376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930667) (lf 12819136548) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42334217805837) (lf 3482023) (lf 7231952420594004721684) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 963865983540641808) (lf 1044942873474957380) (lf 90068884478223274941366282)) (node (lf 8929188018558074372242) (lf 116553870327852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 105015709433912) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 107212584878104) (lf 8707773020082839044132) (lf 117108525670533)) (node (lf 31339772796967) (lf 783709903146827800) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 9150539925943575281722) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 8117233999950018412552) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569877) (lf 878301994572759086) (lf 115461069619256) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 85767007600668) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 860290892048072712) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 1062924286635638792) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 7748542315054057996300) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 117658683834454) (lf 8707746009480191049784) (lf 88859811120682653817520134)) (node (lf 15637995657) (lf 954855485617061928) (lf 15637995657) (lf 15637995657)) (node (lf 16913375460) (lf 105014367256612) (lf 16913375460) (lf 16913375460))) (node (node (lf 11745222795) (lf 3391869) (lf 8707773011286746021908) (lf 11745222795)) (node (lf 33538124849165) (lf 117653516156944) (lf 1062964968565866578) (lf 33538124849165)) (node (lf 6241820693) (lf 7822239238048180518958) (lf 6241820693) (lf 6241820693)) (node (lf 136905775456441) (lf 945864779774967878) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159239) (lf 878301993364799516) (lf 115459861659686) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 7896044216647034552344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556749) (lf 9150539929242110165056) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105473) (lf 8117333079141820743688) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682637) (lf 100066497511478) (lf 129755526299716) (lf 121506840682637)) (node (lf 11658900736126696767532) (lf 9150404801462079504412) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1892455) (lf 860268902083624972) (lf 1892455) (lf 1892455)) (node (lf 3309863) (lf 7231862344203410636812) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 103363488743436) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 1135009371618508858) (lf 129757942218856) (lf 1564833)) (node (lf 1564847) (lf 7896161312436369653788) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 1044940126306500620) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10268778629) (lf 3178845) (lf 8560036929110215540756) (lf 10268778629)) (node (lf 57728185999397) (lf 83567984181264) (lf 8707746011679214305340) (lf 57728185999397)) (node (lf 59928551710789) (lf 954858784151683116) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255348851) (lf 13557555274) (lf 8255348851) (lf 8255348851))) (node (node (lf 82814444134824463330082835) (lf 107214597963792) (lf 127554355527716) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 702645112269930520) (lf 1466419) (lf 1466419)) (node (lf 5839151127) (lf 9298122879135705120814) (lf 5839151127) (lf 5839151127)) (node (lf 16846250203) (lf 1044956066809110620) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302635278484) (lf 1134996726765027356) (lf 8707691958588081111082) (lf 828750302635278484)) (node (lf 16711622839) (lf 1116976278525296664) (lf 16711622839) (lf 16711622839)) (node (lf 1810593) (lf 1117012562409111628) (lf 1810593) (lf 1810593)) (node (lf 3326211) (lf 8117369107938839773192) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3350935) (lf 8707664920497642422284) (lf 1089541)) (node (lf 12953329817) (lf 10939383884) (lf 882803391284674610) (lf 12953329817)) (node (lf 581699) (lf 1134999473395957800) (lf 581699) (lf 581699)) (node (lf 8255266859) (lf 909832138022010900) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476885643) (lf 3309929) (lf 120956211920916) (lf 11476885643)) (node (lf 1044936279962468516) (lf 981877083783626768) (lf 7453376426261984362564) (lf 1044936279962468516)) (node (lf 50033618231379) (lf 105558217064492) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681428) (lf 1044932977064665138) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10182981046450943836164) (lf 138549404860432) (lf 828752499174735908) (lf 10182981046450943836164)) (node (lf 12013838485) (lf 783709901133545496) (lf 12013838485) (lf 12013838485)) (node (lf 1549304248285167640) (lf 1135007169977614390) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139105067049149) (lf 7453115184498247565320) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550627467) (lf 13086867500) (lf 103366038880306) (lf 12550627467)) (node (lf 9150449853405433495704) (lf 756690504405811228) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1925351) (lf 108864469721158) (lf 1925351) (lf 1925351)) (node (lf 3391763) (lf 891787500795248648) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 7305793435686459179020) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 117660831105102) (lf 8707908135768241799218) (lf 10773348921001831055364)) (node (lf 1630279) (lf 7822284270745919422504) (lf 1630279) (lf 1630279)) (node (lf 68727060930605) (lf 882795693293994020) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 85771370446980) (lf 3195253) (lf 7231970434992514236436) (lf 85771370446980)) (node (lf 129205167022219) (lf 864791188308672528) (lf 8560235114981610897478) (lf 129205167022219)) (node (lf 6241820755) (lf 963886874261880876) (lf 6241820755) (lf 6241820755)) (node (lf 16577650871) (lf 1044938474623066172) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 963877532842246168) (lf 8560280132286187012132) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 9150368770466037219352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820241098) (lf 105558351380544) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 115457138689183988937637950) (lf 90169080578056) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 107214061289518) (lf 12348981304) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 981870486713892892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 909832137216704520) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 6567707499954620760076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 909804098328018956) (lf 13355901063)) (node (lf 127005875314855) (lf 119857707090010) (lf 8707773031077955321912) (lf 127005875314855)) (node (lf 1908873) (lf 1134999473396236328) (lf 1908873) (lf 1908873)) (node (lf 7584210991) (lf 860288695306485802) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143082815497) (lf 3539325) (lf 8560280123490093989908) (lf 18143082815497)) (node (lf 11068316684945203691532) (lf 138546787221520) (lf 1062977063193772136) (lf 11068316684945203691532)) (node (lf 64327672045637) (lf 7822284274044454305838) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754200477880) (lf 1044943978019749958) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1253401) (lf 878307490923020316) (lf 11141021734) (lf 1253401)) (node (lf 1515577) (lf 864774696439644184) (lf 1515577) (lf 1515577)) (node (lf 12839492372788973043788) (lf 1116998268758130752) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8658034801) (lf 97865662087176) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730829) (lf 100066497790006) (lf 120959567364166) (lf 121508719730829)) (node (lf 12685107357) (lf 9150422815860589019164) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 860280996711710732) (lf 7047274535) (lf 7047274535)) (node (lf 3260715) (lf 8117306059743079727116) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 115458116829196) (lf 1335429)) (node (lf 1237135) (lf 107215269232704) (lf 7305739413381651562546) (lf 1237135)) (node (lf 11806492703664705601592) (lf 9298113862040845713436) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044840) (lf 860277698713649172) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1138699) (lf 3342685) (lf 7305676346494193844244) (lf 1138699)) (node (lf 10920940896786378424328) (lf 1134990677302771728) (lf 891816088097570876) (lf 10920940896786378424328)) (node (lf 59928551710733) (lf 864791188308672556) (lf 59928551710733) (lf 59928551710733)) (node (lf 7718199347) (lf 15570821224) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 10939367440) (lf 7305712384087305895972) (lf 14161191059)) (node (lf 11289920815357025861650) (lf 6420223625954293252120) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211661586583) (lf 9298276001523035996206) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732084845) (lf 127556167565416) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 92363473387560) (lf 7748479281151949111338) (lf 1269787)) (node (lf 136901614297257) (lf 9150539907251877609496) (lf 136901614297257) (lf 136901614297257)) (node (lf 827459) (lf 981901273039798350) (lf 827459) (lf 827459)) (node (lf 3260681) (lf 6936804508817045258248) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 8117396131735627300876) (lf 4630585349)) (node (lf 303139) (lf 117658683621452) (lf 8560181060790966075442) (lf 303139)) (node (lf 1630403) (lf 7084369471799921393704) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 990873288258060308) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3260781) (lf 7231925398996240449556) (lf 1155085)) (node (lf 1044936279962452104) (lf 95660598984720) (lf 8560199085085080240196) (lf 1044936279962452104)) (node (lf 102158438020455122562727954) (lf 1135012667535654956) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 860290895269298232) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 89620398571544) (lf 7453367401470543560740) (lf 10537312403)) (node (lf 12684927125) (lf 83567984345112) (lf 12684927125) (lf 12684927125)) (node (lf 1794139) (lf 1116992771199991862) (lf 1794139) (lf 1794139)) (node (lf 139104127525053) (lf 8707493781512778776584) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1286173) (lf 119857706909740) (lf 120958225186866) (lf 1286173)) (node (lf 67624059232283) (lf 8043537106642709839900) (lf 67624059232283) (lf 67624059232283)) (node (lf 1990891) (lf 666607518017028104) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 8707773004689676255240) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 8560172032700990390284) (lf 13221798021)) (node (lf 1026913085091496068) (lf 138549404860494) (lf 7748479288848530505784) (lf 1026913085091496068)) (node (lf 12027736550504384708614) (lf 9150449844055423057960) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016824881924623630630956) (lf 909817291058266148) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10470137988) (lf 3342709) (lf 7748515297854340235284) (lf 10470137988)) (node (lf 1053944578863022218) (lf 102259682131984) (lf 8117513259410799607882) (lf 1053944578863022218)) (node (lf 51132995625029) (lf 1135023662652096556) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147509) (lf 990899676537126980) (lf 8121147509) (lf 8121147509))) (node (node (lf 3691175943) (lf 1116999920173121560) (lf 1062939679798427684) (lf 3691175943)) (node (lf 101717107957911) (lf 819738700165857304) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020317460381850) (lf 105560633081920) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105535) (lf 8560027915313891016712) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 95668451278894) (lf 127555966140476) (lf 86322065875085)) (node (lf 68723839311931) (lf 7822203199355556839452) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 990896930509520904) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 8559955859918876213260) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 945832895347048460) (lf 13745036271621)) (node (lf 8486322024707362447522) (lf 1135026965952036954) (lf 945857084602859576) (lf 8486322024707362447522)) (node (lf 58829174317131) (lf 9150539916047970631720) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911023) (lf 891806191083634730) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784716) (lf 3441023) (lf 93469494558756) (lf 1224996691971784716)) (node (lf 1433647) (lf 116555749425168) (lf 1433647) (lf 1433647)) (node (lf 121510330785989) (lf 95665028431918) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 108864469893190) (lf 2056315) (lf 2056315))) (node (node (lf 2214797321) (lf 107212853313564) (lf 7305793449980110340134) (lf 2214797321)) (node (lf 31339772715033) (lf 8043645190834743672856) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 117653516173388) (lf 14832853149) (lf 14832853149)) (node (lf 2105597) (lf 108860778528776) (lf 2105597) (lf 2105597))) (node (node (lf 8117414157133615939724) (lf 1135014320695902262) (lf 115462277578826) (lf 8117414157133615939724)) (node (lf 16980123837) (lf 8043645193033766928412) (lf 16980123837) (lf 16980123837)) (node (lf 16040927463) (lf 860288693293219852) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 91268860657676) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3309881) (lf 9396191244) (lf 1335431)) (node (lf 2214830097) (lf 963877535526600768) (lf 7748479285549995622450) (lf 2214830097)) (node (lf 141300197728441) (lf 819747494782402600) (lf 141300197728441) (lf 141300197728441)) (node (lf 16712016101) (lf 12819005460) (lf 16712016101) (lf 16712016101))) (node (node (lf 2885902347) (lf 3195235) (lf 8560054943508725055508) (lf 2885902347)) (node (lf 101716168335497) (lf 85767007469584) (lf 8560235109484052758588) (lf 101716168335497)) (node (lf 59929625468941) (lf 100063074762796) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315699) (lf 950367) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 116559171977232) (lf 8560090981101837107236) (lf 14161240211)) (node (lf 12550824083) (lf 756688305382555672) (lf 12550824083) (lf 12550824083)) (node (lf 135254360244374) (lf 864791189114060854) (lf 135254360244374) (lf 135254360244374)) (node (lf 68726792364093) (lf 6124949611188743929864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107127827) (lf 1134999476013858856) (lf 7453367404769078444074) (lf 6107127827)) (node (lf 16711688377) (lf 9298140881439586730008) (lf 16711688377) (lf 16711688377)) (node (lf 942147) (lf 1135043453861691470) (lf 942147) (lf 942147)) (node (lf 3293453) (lf 8707709954294892953608) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 7231970430594467725324) (lf 2483200005)) (node (lf 1351843) (lf 10939662412) (lf 8560199075189475590194) (lf 1351843)) (node (lf 11953940565911115702338) (lf 9150404808059149271080) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16846250155) (lf 1062930883168428052) (lf 16846250155) (lf 16846250155))) (node (node (lf 42332338626565) (lf 3375473) (lf 8117369114535909539860) (lf 42332338626565)) (node (lf 32438613270539) (lf 7516553232) (lf 945863681672626244) (lf 32438613270539)) (node (lf 133605361361107) (lf 119852807847980) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130803) (lf 945860937456959544) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525703317) (lf 878304192119652376) (lf 882795694703280164) (lf 117108525703317)) (node (lf 101167016476820) (lf 1134990677302935576) (lf 101167016476820) (lf 101167016476820)) (node (lf 104575551798932480008470554) (lf 9150449853951027707962) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445872513899808129212) (lf 6567707497755597504520) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 18143888187405) (lf 136350381572140) (lf 103366441533496) (lf 18143888187405)) (node (lf 94905178124558541550600218) (lf 783712100156801052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 12818907144) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 8560280116893024223240) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 8117459182130410602508) (lf 4765048839)) (node (lf 56628540153895) (lf 116561319690324) (lf 7453367412465659838520) (lf 56628540153895)) (node (lf 1630405) (lf 963862685006004264) (lf 1630405) (lf 1630405)) (node (lf 138554371817700) (lf 1044940127917113380) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301739535) (lf 3187075) (lf 8560181044298291658772) (lf 5301739535)) (node (lf 59926403964965) (lf 954868679756480528) (lf 8707908148962381332554) (lf 59926403964965)) (node (lf 46734814781461) (lf 119854284357676) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306077753) (lf 107764958265412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 89620667007004) (lf 101166210285606) (lf 12282175639)) (node (lf 100617327796375) (lf 9297978751853001097240) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 1135012667535769664) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 7453232278088559411208) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230797) (lf 837769597188259894) (lf 111063828348996) (lf 121506572230797)) (node (lf 35738221912093) (lf 9297942725255005323292) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906676933) (lf 1044909887320743944) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 90169349013516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061023700435124228) (lf 3277145) (lf 8707908114877520871436) (lf 9740061023700435124228)) (node (lf 1384489) (lf 138551552344176) (lf 8707908139066776682552) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 9150548923247225389096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323242088) (lf 105014769909802) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1543675923) (lf 10939293740) (lf 97867541135396) (lf 1543675923)) (node (lf 11142328850567594819598) (lf 6198808653873847435288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120960574963908) (lf 95665028448302) (lf 120960574963908) (lf 120960574963908)) (node (lf 8255135803) (lf 1062960575552520266) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462613) (lf 954870333855924252) (lf 107763548586026) (lf 101715094462613)) (node (lf 66524816023593) (lf 83568118824984) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353237) (lf 963886874261880908) (lf 16980353237) (lf 16980353237)) (node (lf 2105537) (lf 127552476479496) (lf 2105537) (lf 2105537))) (node (node (lf 270351) (lf 107214866579514) (lf 13556940874) (lf 270351)) (node (lf 1564735) (lf 954848888547278876) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 891817738975625228) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 93467883945996) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p36832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2a7cdc1a10dfe12bc2a04c378e120f2246dc8dd11b52c667cd8c37163a0dd458c4c3787020dec61b4f9b87060de41bf8b549e8f3e6c7a381c703923c6a7a3cf4703863ccaa26c5fb0c493e6e7a08f29038a3e6aa25c065008e0252a24c48f093a41ba9e9c5e327a5511e3a987590e7150ae2168041025a4f5422244c78d42131a692cd252855511621d84350a091b2ea0e8bf917de0f4c5e944598d96116428f5443a61e507ca20c6cb0a3d481e8f490b509be481aa1fc231031d131e09084c6a87b31dc5cb807b15f150ee5bd8b6b07a62cf2a1cc19b095e14faa1bc4390c821702a0ed41d196a0f54655543584621ddc2c843cb88160f2aa19c2090422062aa18c04900ca0252a17c2310b211fce41787f29a4b34941be8373187d349662b83771a4950b602b844ca8572d74595837116f550a608b84c8a84f00640108094a84b17fca0f5423808e052ca10c01d0129507e032827a8bff180c2ff8764862b08f418a541d87b20f7c69f4d47982a351c1ea8d66a8370bb47ef54198876045c26354178e120f2aa0ac62d04760b8c9b454138876131aa08c5e101ad503e2f6805d0c2a0204a06c8af0f3322643cc53018ec24c02a05c2410bf609daa04c409045e0fdc212540781ba0bfa1e6c40b0799501620587090799500e32080b305ad0c2e207830aa80310241158420a7ff3ffc80782e320394ff62e48614a7f70c1c9fcc6770cea17029fbc50b0a6111062168440a7eb08ec04d82c8a7e3117423847eb85ca1faa834cb11152a030459e4fd182f205cc7e844298efe10a282ad06927e24154247907aa7e341a49f8848d20b14fce2e48444a7e3124c834d06d20d2126482853efa14605cc7b853ed8eb21d4437953eb8ed61c929f4c1610a394f9e01e93e0a7cb0824108818ca7c708ec05082c8a7c3173c22347eb893a173c316842d0476026c01e82c90fd6111a423c899108d4f7e104821103254f76082803f09c24d349edd34702594f6644c87b6a7af0e0c35853d590921ee641787b8a7a7015c06b53d18932126c79b530f8c0a4c3a9e7c4090efe08cc21253cd8efe4f2e1198426a79319bc20380dd05f94f1e47388e911814f16337864f0d094f0e3b68418a6ef173401a9376a783173438d865a858f1744316823b01364d6c16393bfa6561f629dec69309da040c09683152777202c3d853b98dce1ba43b253b782e613b409653b581420b1a405c8df10154ece0b990a6a7634ec42ea85d125914ec689e85cd227d0656882828322c506460c8820b03294ebe0a18506869f10141a753ad8f2a21029d5c5dd01ad4ea601b8442a74f10dc035845ca74b0d5498753a38bba4e8602780d6a73f02a4243539d83520694243539b90621ffe47987fea7334214141908c8f8723a43e1539782c2064a997d32f10c1095e38287030b81035e11f825681a7034c00980d6a72b090413c539381521222987c241261d4e462048428a71f080c07b538d8336150a9c5c0a909154e262ec86370cc14e1e026933900594e1637f81a107794e0e2c0859083f7186c37541f983f208240fd53698b464da432d538189ea040c097537f86fa0ddc68f424f8b96093a9bec5f300be115a9bdc07f26f31f6c3cac8e10f294dde11b937585d2094237ac2370fb2093a378c6f50ea61bc29b9c237049d4dc645a87dca6df0a44126536d8f0620fa9b5c7370cc54da645988df11394d6e11b803b26b54d9e11b82db04a14d96117818ea6c708a40c75361819a075c0f0821aa6bf210c45ac8d911694d760f280cca6af1c6c35947eba6ae1faa3c5c78b11a61aca9adc2eb04a14d66367816b06d1215e42b935791be20fa9aac85711be1f629a9c18302fa086a9a8c5d3008213d4223534f89c20414097534d8baa09429a5c6cf02d614729a4c12f268f1f7c3dac8bd0f694d16103888711d21f3a9a1c20d04160c2c3af836aa6831c1c2a9533f814e033299dc43926754cf62fd82a106b601b413d533b8c8202cc24453378e220f22003c007000a4cda99cc1130222086a3a1c80b11be2332184c40f06111d063a087510e854cde3498314a66b057c1c6818aa6671f9c429c89910a54c6e98d87eaa6631d3c34388f1265f23cc45f484b91be215a3c1c78310954c86003800526414cb642588df11514cae46f87eaa653124c8f1482182c2086a3c8c7911041467e316862b233d4c9e45488cd264521c63c58870a64b17b422a48ab8c2a1e1e3c388aaa64718542cd86aaa6430ecc3498316901f1e2c407484d8f0e213298fc6dd203d4c7642b931b91be22ca98cc76b0d0d0c1620783048f531ea47f385db1fe11f9646f87e48fdb203446c87eca62f17bc30a47a98bba178c82b4667918e1ea20b4c16502d200b2331c6670b4e198a98ac16702c600b2989c15d02b600b2213c409084d4c4606e80f8a61f01c413d48e5904623cc472441b8802106a986c0c101e14c2e7ff82eb23094c267ef911105ca43da983c2eb203d497e92f9263092249b292fc4950936497a982d30524de127492f5305892e12449335303893a4a1a980c1db03c6086a26bc4ef09ae49da126c23704994bfe371817917114bf63ab8751034e0f2a97dc06900da086a97cc05108994bde26884e321d14bd697a92f7006200d47e452f7a5ea3cec01d8f1aa5eb00cc01c803f1e394bce17682e31ffd4bc617182e921ed) (ReplayFast.packedGroup 6 0xbac9ad9371a6e2196aa55c6fb1f3619bc15d88bf0ffe208ca5582fca99b066c09281ce8d130efc15c83088d071a243a38682a9970884a64c7730835531e393874b0d0953163d58838a987160ca5754c1838a42c2a5fc15f031d52f606f84a8a977231434354b9808a52de05480d4a96b20ec46554b3818e194417a54b189d24702a57c22d0b2152b623a91dea957080c1df54a98cda1a1aa53c7ad1119529643087a2a94719cc17f5207a8ae481aa50cf7509d23e0aa4ec21f2939527e07c93e70d0d527606181d1293703eca4cc6670f8d525e4388844a92b1be42a053c7a78e1c9aa49c8d31149521e10b8192a8f30a2c8874429881210a23e9c8470fa51fce3f987d48fd747348bd91c10fd64032a36c07b018203ea115c22b2721510e0308063043550e63c687d2a84b1764312541b845e4e42a03c20711454fee061864d0ed6087c9f9c0f70d0a4f9e3d688caa7c3080c0e853dd803602529e2c5d328f14f0e37c88dea77b037c07c53b7a20a174c88953b59e463e041728f60a753039c18246f58ba61bd29b0c04d26c14c8e2e39322a71b0904a434279848209e29c0c24128854d9e20793faa6bb0904a12534d847a4ef2993c5c7264d4d0e120946ca64b161ca1c530d80664eda7cdc76b278934962ea93569633087c98648fd8b0e3e6a47dc49d27cd23e601b93f291ef0ba4a0d48f5880e501a479cb191a4923c620093c291d308dc9ee48e7885a4f82163c2eb058d238e21693a891c318c49da48df8b0e4e3246ec20f268523662179324918f00fc9a6489b8baa4d9a127c237049d2266022935c911701049c041fb8d8207ea41ec7750e790c4611e8310849308dc124441d8802107217ec40705f90b1611d82c4859308ec16444838862120a228c42f08a1115e217845686a310141a842678472099a132c23904c90bfe20382fe88ff10c423f4353880a0d4a180c4070601092e11b824a84a308dc1284317847a0c5a189c23d062510662008418882f100420b441588021052221c42d088510fe216843e888f10b422344b5886612d2229c42f08a511562178454896310cc25844b3886612ca29fc5870a7d150e2c385428953162c254453d8b0e14f23e6c83d0f9920ee41e883a903720f440d4809907a20223fec83d0ff91eb641e87ac840f226c10347c991361f2242fc89b10bd21a644d8868905f226c44547ab91361eaa007c82f001d1f8e41787e28f4320bc3d0479b905e1e6a409c82f10251e3644c878c912b226444a4881913222023cfc8990f3d21ce44c88728beb231c2fa48c5918e2312433c8c710cd201646388048ff3231c3fc487791ba21da087c8e9021d234e47488e6910f23a4443482591d220923fbc8e90fed227e479889e8f1f23cc3c7488591e62212430c8f310c1208e4798822902b23cc40a48bd917a234a449c8bd112521fe45e887e905b22f4416489191b2224242cc8d910b11e7646c879c90fb238443e47d791be1f5a3c0c8df0f0121b646f886c8e9f23e43a748a791fa1d3a452c8f50e9d228e47d874e914323dc3a7489f91e21d3a380c8e30e0117d645385f48b4722842d1489d913e168a3ebc89d0b451f5645285a28fa7228c2d142078faa081a3e8c7d3040d1f363eb82068f5f1f44103478f8f9a081a087c7af021d003e3c7800e8f1b1e3400747898f12003a3c2c785001d1e063c0800ea6eb08dc2e69374a923015427e844c877b100c1de43bf88060efa2a0c5870a8114562c48514894f162c25344ab8b1612aa23ec43108f91206218848088f710c423d44b7886612da97bc4eb25ed51ae21a946aa8a70a6ca294c37881630daa18c29b286110a61198428a83f0904a0f52f9886a4be2a16c435285950de1219436a82f102ca0b5429887650a2a04c39d28114e9630293a4a7c718c49f1539d88724e729cfc439273d4e2e21c938aa6a310b49a8535b8ba24d6a9c1c22d27054e162019384a72710e49c9537d885e4df299bc40b266d0c1e2078306861b103c18642d184860b4216ac24305a90b4e12182d2889b10d422644878872121a242c43909090d9e206836686d710341b5436d881a0db2261c43b09850f3e20583ce8793102c1e443c788160f1a13dc24104f509de120827684fb090413e42d784860b5a265c43b0995131621d84c484eb090413a4365881a0d921b4c40d06d10c8e122832285b3090c16c445d886e1172244c4390911122e21c848a899310ec26444238812108a212c409084910862048420a8cb10dca32545d87325172a47c5e12741500e1219402a6b310349ac533d84824cf2a46d11309ea4412a45c103062a4eec097548980d24e523dec8dd0f79521e987827b0bf611c23e7c7cf040d09e62d285dd28ce09e2a42c0410889520e0979481a7aa11123dbc8990f6e04b23f4c8dd0fd1510e0b094430319205e46e8816a8ff1d0c18a547da8ea1ac2a3dc073031951e63589477888a51d642388d4a8e7040ca1554718456109aa37d3d911a951b60349461272951ae2ef844ca8d308c40c9546780ca01c4238546580e2181422e5463848a1c243818322a8c303a4073802c888b10b4222545f803216ac06b545d881a1b140af8368a8b715fc2c85459a15e47540e19018a8af134c27684e921ad131e21d84c6a8ab058422c5453847e0124a0f85a501ad514611083d5289f06640e747cb907a)) (q (ReplayFast.packedGroup 6 0x40c3c696069bcf383c6f38dff1bea38146d88deb1bde10bc11e810300ba0284127878d8f1a1f82b43c40d081e5a16302807104f95a0eb4186e30dc23c5ab41cec10dba3b1ab40c40d081e121424385af003609f2b3fd555039d59f60bc8080acf7176ca485679813a59de3f0879f019559d62e5804309a259ceaa88250ace317b4228538b8a8a4e2ab37c7e12cd34f64b34566d8e6e59ae0f783fcacd305d409656678dba13b4358566589ea1112b31c1b70e2a0ff2651c3dd194559863ef88bd0d59597e0b88b44acbb0fec5e2565b8a4e12d2b2cc40b081a595e09086a10645595631b865caca7176c97c56518dc21ac2691cd6f06f6348a5a2c40b081e10245b08b4505762cd2b27c40b081e58eab26ccb506e63282b25c40b081e546ab24c6930206591c18a881110164f64466812d07021ac2b23c37506e6590ab22d46f02594f5e34981032c8a0c54408880b27b223349eb812cac8b0ddc1bc9643825a51bc35856418136032ab1fc3b30c5a4fd2b1ec64105b158ee05382d0ac7304b49a3824eac6f17b4b1ac05d08ad58ce0498192ac6300fc096934726e558be3ab87610de558b62f693fcac571a5cb14c10d0969589e3ab87610ddd589612886b12c4722f43ef56218d261ac2b0fc7570ec21baab0ec40d081e586e0328274ac3319bc342561788061bec44f5615902a20c2b09c77329e3089ca7856119076229ab07c043087e5836a84824cac17090c1208306a5af10ec50b8a1b143e288c50e84af08ea156c96b469b8d3e1a6ab04c6fb0e4d581e01f8248ac0b030c10f81d0ac0708c40b085910ea6147aabec6072afa11c2b00c6390cb957fe0729536abfb21c42d155fb82c20632210c22f084157e601a828d0baa57de04095f5a6f24dcaaf9d3ad088157c63ba86eeabdf1dec37755ed8b0257ae3bd94aeabd32c64af3d4c5083957960cc86fb0779576e35e815906a10ea61d495daaa3b0f9415d951ca9cb15b4a7255e38c9a2c7aaded5bd167d5786146910eabbf175c22255dd873e576e3be9390a9cb0f74a7255d9a2220a3c90755d79ee2472c1489100abab4c54016831b06d1574e3368684a70f029c1219386aba31aec1bd86e4ab9f0dec0a795cd8d760d42ae5d01b05d6443aae4d00d05d6440293fd5c724fe1b8497755c78dba1b8c94155c5818e4072a54c60f29511ca632787288a4305ac29055c3a2264c1c9094c9d829e054464e55c1834607c208dc11f0236086aadfc6510c9a3392adec651171556eea7b815f065a063a82ad52d20a956e6008801b01a956de0d383ef03e156d63b686f90ac2545a186c269061956cea3a86aaab630b7472355afa206403c16e917cab0f0564ac355ad87a6538e15d94e2ab570efcad4c825106555a6ab48442ab4f18e416a540587e650123fac2bb07a60bcc3fa87f90ffe20dc17e87470835569611393c90ee61ffc418841caaeb1bfcaba55a3843e1dac061954eaa8f227caa3538f843e1eac3e4938e84e303a4138830aaa93552407b55a1808a0332acfc4b90a39526ea4d81caab3b0c1410b836cab371dfc2c855998c7e0b5aacbc77f2705565637c8726ab2755dc0e7559191921a12ac7c16b0a3d563640d88a6ab1751841854551887610e42a8557585764f24aba83beab13069c0fa55878d7a0d3aac2c76b043e193cac1c0c127e556063e6886aaaff056435e9406aafb01cc07c557ba94a03e2ab5c39127221d4c3aa956aaaf323bc0e855778f9220a2abac825100153960cc86fb29ca0742ab9c04d267d55c61df8543105e20a2ab7c19b0a8155b63c3889caad709a4185821706d51fc69ec87f0aad31854ab3c78710815596028946aaac7011ca21802caac3061c023955fa8860252287c82f03361be4103850f0a8107de0d4857703ed53a616a82d10c8253a2aaec5a705a9548ea9184a8aab704940e655598836555e0e895558f9220e2aa9c0df01ed5546a848444aa9f1934a9454c38eee530aaa6c1a3034a00b2aa5c1610a3d552633387d090c7221c4315547917e1a12a02c1a72809551622784aa91771e8445d55438eda0f84a895541a03240442469014aa7f1e8c33684752a7b2184254553b8922479aa9cc4752a6f19cc254469b8d361d92a9ac67305f954ce30a95318f0e1f6aa97c03d019554b6a96849b092a477aa96d1e3092247e2a95c71107991cfe38385750e7d54a606e866f27e5549e0cc83d503a154961f1876d0835548ea5280f6aa43037407b551f8eb60f32a8ec1990df60efaa8dc63905a554663b6951788361c9ca8ac8d31065544e11380c529e1544609d81330059543e15d83bea9f31dfca7c468981b2080c344550d801e215422b54ed8ee653b233ac305061619d416b550b840653c2a84c7e31091541e06e82bb01ee4f24a82c7ff0f45540e2ba8590aa031bfc23a8542a9ff4c541b554fd81ca12aaa7dc7130aad53e611783a7272153de0af8368a97b19b4a5e54f581ba53c2a79c04d019d53c620d94c501ed53be33794eda99653aea5a8684a9a319343b5856d03361be423a872729a2150aa74c1b30aa9539e3e187cea9cb1c9c477c7cb11dd538e0d086ff077d53860e89499a93203daa6fc20d042e0632a6ec15f06d54e3e9c781d0a9b7531420d53e18f561f249f080f0a9b306a42aa54d78cda12a2a6ac19b0aca534e37c8542a9a320bc47654cf8ba2) (q (ReplayFast.packedGroup 6 0x54c430942c38bda185445887e31d9906fe7778e511d463bdc01a86930dba1ac4b11824e817b02f42358dbe817b02f473481bf05850c065c481fb8f1a34b20dfc757041e06fca488590837f01cc2348b4b0eae083c0df942d1d525a1c3ab840d0ec210240fd817316de2d5c1808b1f0532165c43c86f325fe3bba43cc50b1e0a587c97f430184fe0dc41808596837f01cc2348b4b2d0e21e40df965903f605cc545850b12863c141488e58951705cc3ab87611dde1bac77b86dd1711250eb2c805d0a1602047828e551cb107ee719850b1c5506fe43c81fb037d21e601a80331c2d07ee039846916965a1c206840f081209fc0fd827502e600445b78b57089a0dc418085971d822a2c75041bfad0e11a40398b4b1a56250c71c8e170bda172c0df852710f12d1e3f1824e92870174217840b081e05cc5b18b47128602043ca87db1b6a397c758810304921e1415d809705a239f26dac0ff049e399a695c7570ec23bbc7158e511d4600cc0b982911bea2c7c2918b8907461bca3c6c37306f63562161c073017a39a4b438219041e10343b0840f0812147c6a98d2b0586502c2fd82a104fa064c0088b83089a08941b986230f1a3622161c07316960b0a5b3c5b106452d2e10c820f031a0154756844c8587103405e87611cd25a1c10c851f081e2e0c0bb817905862d9c2268d7f002214a45a5827496cf1d8473496870432147c1618b8306021e345a5c3a31b111e3620687611cd25a1c10c851f1a5610246a98757041e1dc4ae788151062516c9c184191b160f8c60042c38eae1d8437996831b1102f673496870432102c3ab840d0ec2103c204878d08d611a428f8ead017a09d413b830100b2006c00e85af0b62179c37982d9064623cc7378ea11d763b046e28a8b1d7e165c34b82c2951713ec7138ec70f27040c6f58503a8de4c32161c42f099a115c42a885110e20b0c71384fb2c523afa161c23b0816103c019810302e6003c5b382c3169502f6734878d08d602f42348ead099a09fc54585030f2636d46ee8de50bda171c36e8615115222b443688bd1bd6370cb2c8dd30a16041434884b49bd7171c6f547938f1a11a4545827f0eae083c02e87931c7239042f685c70dba1854454878308ae142c7198ea989ee16423c9c05d04fe1334019817301021e5c3ca87b510fe1f6c3c98f171dc20dbc73c8ea89dc33c5c0b9968327ee3c14986965902063ac23c9c27f006601740b980810f2e1ed407f87932cb23ad4081812c9bff21c44284b6b8b9621e6a99824e8a0739a4b438dff1b9639a4b438e2b02e600cc77787610432147c2668757081a10243758ef70b8e1b745cd8b5d16f61af40ac8503095a596428a8ea310f2206cb2495da8a0738ac0b984091dee1b745bd840b16d6140c770857f17493b8620584090e2a0f5cb358eca9d9b00d41274ead8432083c0a1818c9cf317549b9479380ba02043c987830bda03fc22b850b1e1938be00d80d0817b02f4545d49115131d5c10785908b2f3aec2858ebe817b39a43c68469017a387a1a9d37904990c063ab840d0ec2102471741fb9c721d5c2068761081209fc1498e2f1c4d06fe72080ff8b8e1b74a0740bd88d636fc1078219031a00e473484cd017a05cc0fd827f0b3e017404087930f2e4cac3c187b50b2e39e408080ff02620ffc0df81c30186031c5448a8b0602236472f8eb106563b32180c58b01ca19cc75287d1100e2064414886706020d4ca9b8749077a4f8a545c40d15153aa672f82991d813a962c580e5040d2a262078a889cf300e409645978072165a2cfd6871d19165e08180810f2e1ed409641fbad0e102c206840f04ea09dc02c801b003a16bc2d882d9064605cc01c84cd03f63bbc73a8ea30476026c081812d0f624f643c088d50b2e167cb338ef683f705cc01c84cd085e07ec11e8103025a1ec43d987810f2a02ec03e41fb885e179c01c8eb11cda08ec04d81fb1d52142c082950c83f702dc3ab820f042a13dc0f98ead03f63ad40e286dd162138165458375151902f6b43840d081e381413b827d04fe016405e81730072020472ac7950fb6093a05ec0391dde05cc05e80810b2657d2702c2190eae083c20687610812179c7028eef031a02f413f828d1d8238be37583ae817b05cc02e842f0072133404087930f06115c2858f052cb202f47584e058b6200e426682911c0a38bc3f0824e9c5f017401c87991c1f05cc0404e058522102c20681731bea3a8c19180fd2c7137d608196389bd71a4cb3340bd846e040c05e824f26e6175478b40bd8fb21f843c093d9017a04ba3c6d68708161034207942d089a00440098015005e0154025805104ea09f413f85af0b62179c30e82d909121e326f3c8730fc11e36205840d064608643b08de70f1a10c404e8e051bea37ac7778e751ca23a8c2e5823b0c620b74126851f0fb2504c3eb86971dc937d6218840b081a0c8c10c87611b7236ec6ee8dc3046e18c416e85cb0a3e0934a0987d91bea374a702c4310816103419182190ec238e470b8e1b1c46172c11b863105ba147c12694130fb238cc6fac6970fad37ae02e840b081a0c8c6f58e451c9208ec081878102e61e4c0404deb80ba102c2068323046e37ac3c1878108ae04140818def8a12504c7544deb8f261f6403f80c52c0d1e367178ee11cf2373c72a8ea5085e08ec16e809b00ba) (ReplayFast.packedGroup 6 0x4dcc1408e8292870ca46da868b2cb2250c7048e151bee1374b284943865a0ca46da85b72cb2372c6e2894316ce373c3708e6e9b9f373c3708eb69b9f010caa8889a96cf010c05e8b671d8d250e205840f12853716b2c8dcb008602f46e28b6785022d9a6e5c4e909a23c326e2c3291b6a1a2c7638dc50d61371e32693f29b8b0ca4b2c8ec709ba3afa6e1c6df0d6136e6175824c9b631f8c1254daf85be39aa695c6e30c290ffe2f68612820f37149b940bd9cd2103420780bd020e502c14e82a307fe3a246958043006e36e2695c40d081e502c14e8e470bae103420785fb04fa0164a05827f05464dcc3f087992cfa36fa43cc10510f12d1e0bc82c290f35964786481b83d603523f9c0432aa209323d7c037088a4eb403f46d580862d9a1ffc40d081e502c1508e82820f02f473483ff020d1a9e31887f327c50ffe1ff968708e118be1bd8381192d11de3cc82c287ff0a6cb0e4107817a041c1ff85cb0b9239321ffced90bae397a083c1071d2d0b6640b87ae837f16bc32e41079cd202f47238237037e21e46ee842d00860b649b987d90fc21f6c3c1880b0f32211c3c3847711f2133427a84ef09ba2d1c6d893fd0c261b5436c86a70fae19ac083805d1a55041e1b78e692d0e0ffc6d7964b1c5639d419483330c5e3a8c76588a70766206c18b8313020e0d426d8d6870bda3a325a3d687081a103c5a385e70bda09f475d8e2b1dd23b940088059003a57e4b2c816f067607b40a54b47ad064ff223bc1bf1c8e0b64206840f1bae5a1c6e586dd08ed0b66021842d046e102c206840f04fe0a4413a82772c3a2d1c6f78011003616942d78dc305b21a4c6dd8db10fb21f5c3188dce9b63102c20782d91b76226c1288dc705ba19946d883fb01a9377605e8e8890f339a4723887904fe0a44b0e8de490f321e405e8ede90f339a4b438ef71cd202f40df8e470bda010c9b987e1108e11143cc87d90f0621e4206840f1bca375e032827d1ba716942d786609b6b102c2068a8b822a0c8a43cc05d0586149422b46f586e234ca325c8bd0d61167e27a947288ef010c23b93728587017404041bf9d1206fc325859f1d2e1bd4731804305863784b0e829f04fe3b0c9b986df08ef1f6c3c3962c8587010c2f68693047a10b402e829115160b0c3c187d7088a110c22a84ef09ba11dc7888f091dfe1514b4046f59d2e391c349840b081a103c37a827f052209d413b961d1bea006c2d7862d05b236ea325c1bf0c96397c75880432cb22d1c782827f1b69192e216968710f239447518ef3046e010cb2c8b471dca09fc34884dd26e61f643f087df108e22f447c88e70d6637bc32587d690f33a04b2c8b4704fe21e47318f09008636d626e8b67aaa24dca43ccb4704fe59642f6842d0816103420786f51cb21a4426e887904fa16bc2d883230046045416c8e171c8a010411d862d0fa6111243cc42d08161034207801b003a01941918db90b6e23e416c883f1c8a08ec43c4b4788161034207827504ee00745b346f5808608dc2f6842d26e61bd43f087db108e1e1c22284432c5a184c35386490fad06feb43840b081a103c0df8f171d0236d400e8065064616c413b8edf1dee37947338f1904fe00dc5a393729b6b3a04744840b081a103c13e85b10646045413a827f2cb236d47318f091c7a010c12784df2aa136d6205840d081e09f42d88323004616bc7238db51bba12247474b4b908e11120dfc1bf1d2d250e05382d8837f06fc7238e892d0e010c4a18de11de6587414f827f1d86093c3ed87870dc658b24a1cde71d1e250c5a5862d1cd52d2e6f38e8f1bea1a2c34b8b4b04fe373a5a5c943008610342078e331b76374c16f824d0fc2211c2218445093212742668dd7169636c2719c043081a103c032827d0b5e36d412687e1108e3a4c2218499093a3a549c58df09beb379c021842d1bde08f43ea87e31b9e09fc1274dcf881a103c13a82772c3a006c2d784891b9d379e2398de71bb937beb43840d081e179c2f6827d00ca372a6f3c75d08161d8c206840f1b6a16bc321827d00360b426eec48f008609446e2c7e1108e110a6dac40b081e0b7c1698e6a837f06fc1488e66837f5a1c0df4d2b88ae149c0404b4b8a8a02a4264848b003a16bc13e4b47806e1f8442388e3093a123c5a342c3806a0b0a5a3c5ed00ba1f643f087db0f061e643c388d9010201fc309822301be19eca914a8b806a1f6412749438816103c3c6c64101660b620dfc40b081e3b7c77b8e671e32010c0df8e7f0586238c24e848f1c2a3c0c054963c85872d1c42441bf8bda017416f824d0fb21f843ed87830f321e1c22b80810a4e185205ece692d0e102c206840f017a16942e185a70b52178c2ed85df04ee09f413f80590036007403282d906461e3422481bf1dee3c5c75a8e671e3239fc21785ed047a00d431682df049a1f643c187d708ae1a5c28494131e1906fe205840d0646103c16c81bf1d4639247588e6d1d6610bc2f68237006a18b416f824d0fb21e0c3eb84570d2237ba0dfc40b081a0c8c10c8761047a1a4c28f941312860b0c0df84d31dc90b0e36e840b081e0b642f682c30c2a391443c88a892871a4c7778e5f1e0a00d428584d3021a4dcc6f384b490f317b421787d70c6218b42448efe8f1b37946f08dcb1bba36e46dd8dc30c5a10bc2f686dd046e1a4cab686148b2f)))) (q (q (ReplayFast.packedGroup 6 0x5a7e213820907954d3e270934eaad31724ab44d1b8d2e346a722c03b1c8957a611395e88d4f10c4353546d843e51b26e1c5c71b8554ce04d9532aa471734a91569d807a38ca72fc5cd1cbd5876ae5920e8e531dac39455bb871a56eaa77c77329dd52ae1ed94aaa9eb089ca7a42798bc609e29aed61d26b959be274968ca5ff173c97f45f78bee59ba6fbc5d71bed36e601d8db8ad3700fc9b956918b92521275bc2371d6d3b062f78ec09d4300e47504de58b9e3792b2ec3f72cb93a962038ea4ac7f0b8cb1f553981ca54e2a80c1a12a014c962af9324acdb175cb48416782ce59b2b4cc3df29954dbe01a936e9c4f010c71355e587ba5792a92c2212a4907de11681f6ad2f08c49cb56958eee516a47dc42d11f523e621688f891c308ec47048c7846e231ab34c0492cd150263bc9408ad270e6c1fe56918086110ab47c5c911c55a362e98444ad171514245558f8d9e563ab44c5f70bf21d92b39c57b2ce55a1e35d834ead07029c0518308ace712e4b395681804600540f380ceace706a42a9566f8c6617642e0406b80d6086ab36c26d06d5578614995e0acd7037c253534982064d22b34c2a92755253e05e82831b7d25364a6894f0b812a0e1108227044a2a0ab33c64f0ed61a12255c0df0cda12aaacdc2332b3537de0218df6accb029c16b565b8eaa1d6c39c56518eea1baa763c77d1d8d549e1109526a933088406080df2932549ab23c693062958f643684b4ac73142cb1553fdaace4ff21c9c393031d58b6227860708e14d2601f934926e557f6afe84b4a8ff040c349947f1bd558a611b88c7277e23822cbc59726e557e60f494f2abef138435855f5ac464dcaac0c03f025955b642188b50ca955662db85a90cc9554605382d4aa83016cafb5537a8ca0ad2a9ac6dd0d5554ce17081c9019554b63238610aa471c643555517aa660932a16c5e3285954360868316896712cc420536f8b964dbaa85c5cb049952ee60a80c115f151ce31c82d6a8735604254541da8ca11c29fac05528d54eee147824e89671e1c30844518f0621b425a84b30b3611d4228535780be17cc22a534f8d223c449a752ff891e10fa3c5c78b1089110609687b5108a110278cc5df292138f671e88488e4754543914f17825a3c46a3786b297371b845cd4f0d81ca54d2784d3d502513c162968f0390fa210277fc1eb01a53bde3b9866d044e1e7677b841c8f131e743c44ef7a97620da779d5150e493bbe1a980849b5f1a4c0818445107e2124422880b0f7236ba774c63709093b962b680c3043e1dac1f1950b2ab13b8638981b307993b7e2e988cd11aa202c423800708893b663b686f92a2d3b36a9695409d973f348558491214d3b1e11783ab27213b0e0818693025a4eec18b4613aace184a760c5c91d7f1b8c14486149d77171cb334b41a7b221cc5a0426580be099275cc5fb1ca93ade17588c69d6b0c5c3f68e589d6721b43d84ead90e62042754c2e704a13a8e36e852a9d43070c9a74e7f8c72198273ec7370cc939ee31b84889ceb1aac738c64d0c2139be320848a9cdb54c41264e698866042c04c87809ccf0a44766447f813a18ac23f4e638bda017422a4e5f9b6a070c46a93d9269d396631682e527e939561aa827a9ca31c2439d4e4d8bda185223fc49708fd392619282b69c8b4f6c9ad4e4190ea38f63dc812c9c6712742214e2b8eb21d4c39d45218d9e1482713c03b006a3caa68dc10d062e346c1284e178a8a50a270ac0432bbd097e15e825f068136be45e831711160f74359425f9be2391c744825f1b5e141c704c40b081259b26d7c4cd1b5e3a6a6f0c8bd1bd536beb2785d7008655446d7825084bf097c7444dd7862a346e40587d884bf391c15e8df11bc2097a160c2212ab1097e6eb8e811c3e3a7408185d7008610b405e82390816103c3499551118e4dcc68d825d04be096c67582bf058250e268dc40b081a103c68d8ce70576326a6fbc44710921f8c1284de7821a379a6fac5d7008609426f7c5d7008659ca6f3c697096d3796247862b0cb537862758e1e9bbb002c18b4dd7ac9e39aa409c31710261f52415c80b1055373e3b8841c995b0f8c6564dbb815215142434b4ba8ee1aca43cc3151696204215ec879057a391a5a0d65b02591bb63c087b0857b0af41978dcf2cb20cac1938e9d0dda3ae47138ebf1d6e010427a94771b691bb674e832b057a0cbc6e796591d12387c7498e85020a13d40208db52cd2235215ece9d1d123a6c6e78df12c96596420587570ec21024a47832f06560c9c15e8e1b1cf639bc738804109ea04145a0934f025a05c46dd82a90dda39f436f941c96831a4427a93d911aa1acc38a8662857b3a0c742948f085a102c3ab87610812387c749804109ea1a4408282bd05521bb474b86df283a1ac4a37812e857b387c05e82390432083c206840f031636fc02d8171025a2d143d896470f022cc415e8b409b9f3a742e98e8890f321e42eb85d51dbd196631686589b8b008c00a80d09287005401180ce90f3250c70f80bd1b8a0a04744804326e61f84423966509d621e405e8043050259bc9b94dc59d12250c70f8df11d3a010cb2c8dcf04a237147494dcfac9e39ac74182db064a3a126e2c69109c204143ec87e10fbe21b49ec88bd096a04b429386b09b6b13845b3c69126ad250e7448329017a010c4a188d70fc6) (ReplayFast.packedGroup 6 0xb7c88252f1a5e2461416d9110a5e74ffc979917d05ca4762979c2e125e64612bf9d17d23b20b7c88157f18c5e2cd2bf7c19905815fb611f825300595b3e31796cf16795f4e1f883cc960b2c14be9519d8ca25f7a89ac22507025f8a825d04b233a0b7489a57eb87aa0f7c65257e987b234eabc6c11b09892c161c08b049a9b5e346a657e78bb21982bf2c2550cc15f8e3b9841cac1b175cb0657e186ea0e045ab57b5a0361b7c80f578daf6a0e04bc657df8ee61a12beec11502955f6e10e955aafb300ec5b557d78ee61a02862c17321895df661b977d282d5f5621b843508e15d2637c819b0aca1502393d7490e4d5f4e5f3837316215f461918340af67045c3514d4daf66255a5f7cd4d07ae0f8c5f74d4d98360f546a657778cf25ddabe7c09305695f363aa85912f9715d41de57c98aee50ba1dec63b0909080610083bc8af315e439c57c782460642b61d6c324e15f162bb94aeaf8705240fc57c184161642bdfc57f0e7953662bb94d8af275e4c6ad57bd856e0d6c1584a9d844a087454e57bba626064abd1c121099138162ba873895ab0c64bd183ca959f2b54702838106f62b3a56acae1152a0dcc56a435386a60202bdcc11709fd5ede00b8025019d5436349950caea3162cba84b0596120dd458257b5af1a0dd449d57b394520dcc4f9506b891a126c83556c3834e5b0c1e557b18ee61062bd7c77108315eb608b814aaf5717f422e4d37892243725adcb5b06ea2de2691cd371a45059e0b395d48cf3169433c53f1a7e217f423846798b4e19e26a5c19b0332352abd2c7630eb61d54bd257a98c761222bd3c0a50146086abd2c5ff04f95e8e1088368af4310ec21a84feaf3f013406a979d8046052aa8ec3eb27992396a8e88e52c115e6e0a6836caf33066c1035797803603a433a57958a523542bc9c5651aa95e462ba959aaf1f15fcacd56bf87de0c84b5f578d92820dec4f0578b921e0dec481559d84860904122959caf130e7c214578790d220e2bc2c0932ef55e0e1ce8428aeb30e34bac578187ea4f32bbfc58b2a021bfc4524cd1998e32ec23a8cd0905720ac1f4577d835e0b52bbdc3a12ec55de609e8190aeef18cc32f5775848209141b348a5910e2292ac9d5e507ba0664ac957738c661982bb8c32107955dbe2948ce0ad6f2f441f18ce2a53b4a74b5b928ea1db43b426890dcaedb006401380d4aed70e8caf756ffadfe12aabb4c0932ecf0e84b4b564d871609a4b26576584d20e5c1b5576382860642b26c31d06cd55ae21d84370a3118be317964c91bb091421d86a10b810e461c8956b04d22372bb0c6230de55d7e1cd939092730e6c1fb8422926f24dc49c85c0938326fc4e085c0aebb0e34a7b575b863a0da2bacc31d29ed5d5e37f81a10a81577610595dc897712ec28c5527818e549abaac6a90e495bfe0b096feaea703ac10d575188ea50e2b98c51f2e621462ba7c0ab05a95d36a8088632a715d2e37c819b0e4a5d2647781ceae8f05242835745824a074a2bec57d29b11e263c480caae870f0416957418f5620a2b9fc31926b15cf60b5836ca8370e74a0d573b84d20abab9cc6630e6e566a3f3c7e704c9563620286bd2b1a576ab9bc2090aa534de1c083731a6d5cd62bf8506ae67530c331573182ca1322b97c26907160abab96c21106d95a1e0a796868f0b1e543c2572b8aaa153c0d69412ae5315d42aa5727902e0d42b92c8f12a2a5652b91c5ed16d55c860218446ae3f11242f24eef806a3bba982d305207640cc2479034ae3b3f0c7da84971e695c6e6458381165d5c662749717891e239a9bdc1b3035613226d8c03526de01749bd48b19b6222c2b8ac043007641621b5c16b06d55c4e1cd8428ae23010c9b9570f8a8a1212b06c0432c1909962f98264ae1b4b7c83f849125895c2e11083e311e15c264438832ac1b5834b365707833655e4aca57059d8e2f4a0eac52519b1074e0e981fd03a95c0e3ad87550e755c062ac959aa8e30fd4a3856ff889e147ab7ec3c1067d5bee6d28d6506ea34c261ecc5506ea30f2628c52718a15be61c18b78adef01b413d56f5965231541b98c3cade715ccacd56f1815203428a3d13d1fe612448a356ef965232142938c7caddb360c3278d86add7193c6ad47fd8ffa232a8a8c1b3079d44e689c9147227a12348a8539580e24e52b6dc06d2db55ba6327865118c958563b882252c295b9e23a906cadcb1d543af86f2adc7119428f56e18d76053ca0356df80ca018c1b656dda8ce09ea429c1e901a51f9e3f3885326f95b6e1ad827aadb3125c25456d7814a077406a56d5902e576ab0ad5cf2c2a1062b69ccd5070232c2b68c6e122a95b3e1ba8b30ad975b2c84556cd87de59927a9c0331ea521e6349810310f15b2e0b98f56ad93193465b56c78a4e336237ec6fd09015b160f780d2a28b1d543af86eaa273451489c8493226d4516247849922895b0e19481f0ad834eb447156bf834e0f2ab5ecc2f0c9a308ab5dccb3196e19346575043a086123c81f56b9ad7244dc24b8fe6ad7312742478feaad6f124482556b5814e0342376c6ed025d5ace96492e10922420ab58c04501a15abe6158c610ca6321ab56c04109ea5aae34993c4ad53202c18b56a7990e0f8462a56a58d26040c18b46138c26110ab51cc5907ca2eb2005c00b0195591e0819646ad4330bc5d383e31841)) (q (ReplayFast.packedGroup 6 0x161c23e58e589ea04aa189c6930625638e422887f31a1638627c9428b1bf13e470b58d98b0e6362a4bc4dd088a525cc6ec5870b121a4425858db815200b2c6cc7190add635e436887ab1ab004c22658d390fe214223dc58b0b0e18ac23d58d182e614b2b38c58b0b1259c2c67c87f0a5911f604e847c911f212c44758cd822e00b2c65c7832c6d632636193e8b18f017422958c583d252da04fd32b013e0b240ce878088471de421146c78a92132426286c72a95630e315848087ff1f641ff58c190aa1e0c3f183ff91524dbc32883fea9d71deca1746578e36173432b40e581ca53aac5fc40d0d8a1d92c5ec259061539be0598e6eb1770fec3a058b9802e00940685625a5f609f2accc7370b214efe9df825087870f0cacc50f18baa589286ed0f121ba123487358b5a67662d424458b7a41647e424b90188d331a7434c8764b16b039c18458b38bf609eac58c21d043e2a3a390c21f07ca03040e8455d8df2157439058af844e0f8420d5583843e560ac56c137028a5182a51c0e5294562ae36086bf0b8108ae3be839f0455579e11395e6b1530f449e658a78d8a0e64af758a5844e037c3b9866d293d53761cc94dcb1471b0c37558a1844e01ecaf3d5e701f1627e30d861f04ad62763ba8738b13719b406f949eb1331194b4b40858d86147a041c0850002020ac4bc5d311161a4c7885873a41a138c8f4586fb0de61cc147828921e562563368130834b18043b2413b8ef61642099c13b0266103ca30821b034a5442c49d60b005a5184032830ab123089cc1b588f844e106aa75c6732bfe53ac17f588dabce03daa6dc15f031503c611394db01e1622ea6d80fab0a7614c8f1920d09ea42ba0dfc5a5037d61be8e5986f220162268f1920109be42bab83c21f07ca0304b8358878c7a1212c42c6350cbd080641a8831102e208c100834eb1071d443ac86eab1033c34aff94eb90d2201a098c77329d6105a095c131000a04aac3fc5d90b5e18d49dc86248cff11d4336876b0c9a158437c867f119220bc434854330fb080c2544bab87ae2eaac3dc1c503924292a60d4c12035310e5d68c5907ba310ac3cc4f51bdd61de80d987585ba460ac03d1e5203612448fd569d8b9e5a726dac5cd1b69397e01c8e5ea2a7175c8a957f383d6601abe9c6452fe55d9638497d2953b088c54e57298e0e5ca249cc77912715d6e364975aac9b1b24b2657598d8a5d92b43c37b2d0d12ee36384baa8b708c4a2d54fd8ce653f2b37c0372cdd36e62e88db8ad7f1b24bac53958e1a5afa2bec7070af90dae367836a8c0b18149ca450f8b0e143aa1cc58b2871204e11e8812968304145a052d788724b5a9f8d7d527e161ce8b58281221d61c639b8342b0df0a148af586d86fa0dfc5cb5869a39a470424e900cb0cb47348e0900d2202173cc34950926b54326864986d30ca3562c36c37f07062dbac35c2eb21f161a6221966d007a3f8a87dc43921f65ea2c33c6e10dc64842c32c37d1711618e2768e44a6170124a08504b9fba412a984d30930824c2c16e901cb0c30a148b6580bb016617e27484eb21696176859920f237651fc9094c45975e31141ea8c4ca00729a453884af14bd3f767ee9002afd732bcbf58bc6a1f700949fc4fdd85da0b8c1748fdca00743ec7f282df200543ee17590fab0b71b74a3b58598302086ac2bd209241a46dca3f90ae8aa708442a948919122210a083c5d70086041a675cceb19de0f545eb50fd9aa20f7c5ff5005a1fa0b6c1739004a8ef174c02084f528ee1ad2c2ad01b050a3fdac28d85123ad614ec2990b509de429ac29c4f309e247a2c28d103050a4582c27c3751875613611094b496d30f545b4584b89ee50b2a5ad4b52fc56006c008c54b0933dc48e5828b22bd30e658f8c4d06e630e2c23cc21185a0dd460f584598422c541c08c2cb08744b481d82dd231d610698482df261560fec1d920eb07b479424791faa1f70b9417690fab0773e041489110b073040c7225837a96a5322b55c6dd2d5552d6a5a97deb06b135427392e4a1d313b427284d321d143f687e82e11fcd60ce6588bcb07aa329a899c2db1e4144c6898849122653fee7f882831ff560c62ef97729e3f3c7c1428f349fb73fc41458fdaa19b174c8aa50c9963e318c1c08c4ca18f431c86684dd219160be1bf8379192d60b61468f5ab057041426f942ab05337d4c13d5092cd9609601b96aab0470d0cbee833ab0430d0c1aa8340a6f300d403e937904a1607e2ea9212b03b00ccc0dc17301fd60662ea85cb25dd454e2e785c922a5605e2e585d10bae4b12c0ad21309ea42cac09c5ef30230a145b553b7a76e17542eb91e8b01f1a449e24f4d9e9a13d426f92769e9b49a427092609e8b1a443498f8c9e87603c7a18f4509ba3d32c07d80f09ea137c7de580f9f5213847d1580d8d261acac05d1e909da429ac03c04d09f25eb2a3cd4791efe601c7a75479b01651e4879580b85220a0c8b558099efe0a3c7a7580785220a147ad58058d221acac01cf811e9e0b7c7b0580198920f545dc57ffa306475c16d910eafdf0f54bf74c3d987a3212bfec029048a30dc0da52e78eaa1d7c37752c9a5ce4b2426992bca5cf134427492e6aff7010427a93c4a6e30bac9b857a38d425e8abfcc03f1e855fde2e89372afe7173c9d852f1a5e25fcabfad10f23060b7c90753ffa2fe) (q (ReplayFast.packedGroup 6 0x48d402e8f51223a11a4925921b8dba03fc149921b06621d0491081f903861c6c60d990116253d462e68f50a6f3117c91945a1a36a3d8c25b93792bf910ce0b98105086600e42d055fd82e6041421984cd0072117c91c85a180ba142cafe85a10b36115c42a87b90f36003c09480b900f94de67b18173096e133401c85cd0d22117c23495fd26f248daafec173020a00e402e850b096a658c43a53798dba590a7b1c4b7093e39c491d84f70c4e133424b846b1f1a3e2c7ca8433020a19042e6869108be3d8c2348f8904763e4428585ed2bf948ee2358f8e9ce3125c73884b726f213dc244923aa6f3127c24b848924793d4675b93790fc2030c9ec812a9ce3125c738846b09123e2a720ce41322539c625b84cd092e5e647388691020a142c7a884b51bfe58dabccc45f08d212dc2668039246e48e42e28eef8dba05ccb214e718912490225bc497093e50b473884b7002a03f4011844d0b4e3bbc0b9979930c64904b45924caf334474b4591189ddf12dc00a942d1ce211342ed845f01fa00e40b98eef09aa5e62777ceef1c8a447a25bd967096e39c4a16846908be3bbc922911f02e604147224eef807205cc7779117223601742859637020a2154cb1c7b90f3604a4061807c896f658c25b8e71285a125ca0998c30a126592cb1c4b71ce2127ccb4924328261424cb15969b2c6142ccb0c45f2469657e2e294130a12657cc6199612239657e2e2995f2231659e25b8e71285a00e424b849f02e61354bcc94130a12658cc619965a2321744234845f247e657ecaf9230b2c750b488e85d108d2117c9259961a46a657e14898c12c6d5e66a16911b05d611a422f924524664dbc148847788ee1f8225bc4970b52113400984b709da49042db8488896f16a422680130b6e125c25b8f5188d2122491f44b79ce205cc2d4844d002616dc345942d092e127c777911d2232122c22f8537222e12dcb45911a896f041425b8dff322d3bbe2e2803905d64dbc14887e11dde4f643cc80c3010200240944e71a85a5e64235846908be3e447c485ed1ea217447ca935b0dba1f7c3ed88bd0f0e39c435a579988d65e62c61c54509915e662768f94a63b037c11084010b165f8c77b88392f324c72b19c23102be0e54b1954dd8d8a537298ec837118a20e443487ab0ee6089cae9866d01be171425480f70c56030405c865b263a630ac45c22707be0304c4554c5a98a03d216cc14f05b25a1acaec3a7084154a610f80c32a51656e1ea94cab2b30dcca5a531b85c6196c98d93e2b2af06641ee81d0b20f1df4c834db1852236c2065c09d0392125406559558ca62cf234dc69b0645371e3b58dc6b2a7031c16058cd9742194459e56938a0e5a2c28256438d220414b214ea98baa3aa2213c4292d26109a0ffcd23174103ee02398cc81eb03d40ff80fab2a310140a787ccb29f139c27290b4b29b083c10c818cb2971db40cd856505815dc606f9612ab57089cabdc0df2af612aa994c48f26512e361ea94cb033256aa3fecb9516722a44bc08b0d01821ff45cc83e50ed6193cca5938f1192574c5c647fd8ffa2e5c3be823331f51ff65ca8a9116725e0458680c1043e2e04b8986511646183c34188c90f5603dc06f8b8c8e1b1c34bb842f185e21ff4340594baf022c342b68b80a3230b948c85949842207c2ca3d32f2a71541612d80dd0cde23d4a8280f8b05b0a041418f70a18f60b48af4f4d8d8a1bca509cf4d218d251e50b8a13005925164a38945005965163078294b287172c12559418c6e122abf8d7a306755b3eb6797f0b27f090c98489a8b27b173c2e485d325dd43362e490cca0ef13442749076b2771764c9b865cadf30dfcb7c4d6f97420df46b759398ca2194c6d355bfab7e33843298dac970735fc5c18d890a4a2e225c1c523170535fe5c08d7f0a4e3612c9bc5af0b4e1892c9ac5b30b561892c99c5bb0b5a1972c98c5b90b561972c97ccaf19860e0459b592d8c1e19fac95d58f0c0a0daac94c6c506d10c6e18d8364b24f1d6c1e55925aa9a07c2c91c0930321648612d8d1eb23f00e40e180cab23b3264657837519855b3e20896cea1db43b427584d52579646e12d915eb0f718b432d4315b0f63f340e3900e84cf17bc1a382890c2a22a43f2880b04ce002418a591980a64eaac8bc50b2c6d645605396b0abeb1754afa9804b2271a4425b55318b960a449b795311c994d961d39364b1fb06a4116857703e955be2af956eabbb5774c898c4cabbb57746328767041663f2c89c77318c157763b4876d18c6577462658fb873e63ea0d8c575268106b60d881acb1b70114c6d591184520632abcd5790e49545639295152f5d643ea8a841aa7b7581c01f810327b564361c493ce970714a45c1590b8366642638983cab20f0eac11784249b3f367c2948b90b20b13b471d590380aa11320d6c1ad005964061d281908833555420c58ff808e5eb2c7ec3f7084d53ee0d994fab1f70fdc2124ef9afe63be2385c70b0e1e1702a4bc5d3292d5e76009979cb1f3139476b58f7ace23732c69d67131a63a8ac6bd8d731b963d67338e5ab1e71f8c44158f189da36da23ec03d08fa215c22158ef8d6221f446758ed8b16161c05086310905223e23d888f31b1628e3bd98a2b1d700740a558e99e165fcc71f4ea38b123a8ac73d3771d914d569aa8482b18b0134c62447d8b16) (ReplayFast.packedGroup 6 0x14024ccc7ab01f125be1cf93ce928f3ca48998f1c90c7535c43188de9283030ccab491586320cea1ccca170732266450d8a270cda245421a8439128e27844a08a2311921a143268a2d23be25bc2c1932892df285c48a8027086a00644b780cf01864042511c0df0f5621a407b94d7018611d4511896e928310d421b821f044625bc4a080931451278606f8435086e27844fd80f501ee01cc10f896f145311c4a618607145a19fc511ca23143b15dcadd49fb81be124424e94d7265e574a4f0c66d0f461eac43088c929ae123c342494781be1dbc3b58a29145a188ca6197d512de01cc10f8a1f01f254fc5114399943624541cc894713c2289c516876b086a10e4c988a170c9a3e9c7db95d3092223243d580f493c3289c4a38a2d0ed60e6413f8a1b0cda10d421b843908765bdc2388a170c0e64d4326867f0d0e1deca758a2311825f242ac94fb11a625bc4fd83dd2c11251e21c843b128e27845114947922a09fc50d89472dee24540138435003210e421d877728b650d450e8583142e033c4b792d788ea030c828d06709a241424a3c537144e286c06f84370eee251ca6b886b0f5a03e410f822312de25042c193832c064b5a4a3c02b0042009c00c8475128d0e66513891504fe286c06f8073284e0e645168a1f1446530c4b78a17043e11d407c94a529ad287e21c843b13c31c1c2ba854e8733289c50d866d0b1610dc21c843b0ed6278451194fb13f6100c37d973d07321d3c51486b70d72552c50f573d8ed65cf24f0ca2714361dac33686f913c20e64b9ec8c5142e193434249e1944e00ac0108027003228a4307867f128d0e663b58a1b0cda162c21d877b31925cf450f839913c2101435e874eae7b1dac21d98c9143e162421c866d08de285cb7293ed0de61934c5f86b72ba6278445f88c5080a585c3a789fb0df253ec51156fd8422082c0fa56f7922a250403d8998ad731b0cab5567d886e10ecafec1610a3556ee0d48550a54b10d421c897f254a3b3451a552d8cda292aa40c4350872415451a52a5a54a02dc0d38a03041224849e68a1d027629843b8948107ae530c5315481a9e24e4606f8a4aa54b4a949e68a1ca54b28d42a88a5d2986298c2b092a4a48710dc21d814f02a2490a9bcd56b14b54a9653185ab0b7226c451a866507c2194c95252518a36296a926c4911469490e4f5852114b5490634e84c2a47f0e64a5f523dadfa0d0a8a3d6b9228d48ee1c1837f16f948d61c7973ea4631cc43958764a26f0f5cb044feba4623fac01e9136a46300ec0219050a44f18cc31a8764a4470e7421047f38bae1fca556c52715593abe1c68eaf045e1d4c9c8521da7f2170431c8308a4371b14af851918a4e33828c4d7a926760c1a8a9c4eb0da944f6c0b9153227a171489d512b826a063a099c2290266063a88ec20d031d434e88e90cf09d2434a88ec4eb09da4a4288cc1650a3939463bc8e50a18749842699268a17f134483a46018c021b0c22e4f518c723d422cfc5d30b3d42f609e9362a10f0fd4a004f8f8d260c5a7c5d12b0dba44ba7b1c529165104060dd8101025d2dce3fe8b72968313545a04ddd876637741644f51a8e60b4c055830a8dab175c36a4eefa61e4d64a324ebfa7aa04aa757c389045e56ec2104e758ef61b0c3794e718d861472734c15f2ded099e34982669c4b520409548f791ee4444173901c9c431b3cb9e4e178a8a5e8a6d8d213203e0b948c346aba506464481e45a18bde3afa2a5c05b0a9510ce26a843281db127407691b08a970a1cb3e44b78c7a152c24543ffb19e21420aac0ad090d043e28592268213152cc4340ef89a648ba076c5a1096e125c24f846908d603b491e90bb247e3e2ca4885e32482446436e82eb2a6103b623584690b4212dc08490c11e7e171407690bd001a430a076c5a100ba00c42e284b7093e42fc7128e21085e12b427b8545285a39bc8439093046e0bac148809b0c5a36c41ff98c10f0203bc076809f2c6e055408787ce821311ac23485a1089e125c24f8055021249347c7924b0b9a003492184fb022e50b422685a932bd042623485a1292213f42e185a70b52178c70b86ab1ea2447c7578f6324a200ec28584d30d220424146921d1cd21f647548333244539a643684b102ef14dc24241098a16017401d8237092e36e43ec87e10f0621b4734879908ae114c25a82c300fe17c4084817701da50e2355c46b0b4239c400691211f2a0a44c609916801b142c2f6842f0dba134c3488e75001a002422b88510f06213445e88a9113a54b43554e71a2363e3417595310dba49222d0c4b7092e127c73885c508d6117c7c490b9246a48c4a4884fd0b52178c91c91170dba0bac148936f0fbe1f6c45e87870c32193499184d31c2e48ca25bc5a1096e39c6234845f246d12de24f84b70b4239c426680390b8a11ac22f8f891dde48e2738d37909ee65822d0c4b7099a168427b8e71223a46d40828e758d2217b42e6850b0dba12d4437886d0f0e233473a511d9ea210cc2348f6388d63e427a8c469248939c625b85a109ee1334924843308d63e522d0c49f249a127c91d849f0b42125c91e80b323120b9425b84cd00ba39c488e81731ea139c6039849f0072048c32280b708d2492c0b9921a8b4312dc26680390246125c24f8645016e39c47b180730b4213dc91e924d0c8205cc8c482e508be))))) (q (q (q (ReplayFast.packedGroup 6 0x1d642ab8a730d6e0534487834f102a20c440c8869105e15644e38a81148654e437c847513b2150c1c881fd0eda10724b3c0ef2ad61adc21b843b0a425ae4b3e87530a36082c828814d121e0d3c40c882f102e101421c82110eb2155c2ac89c712ce27344f5858513e2252c4a889591292540435484752d8624fa4f8c4370876146c21c956b04221d642ab86b70a5229745258a630b0e1be43b488a10cda297a4f5c581130e25ec4c885870df21da4450866d13152736b3e89dd139a16044bb49dd805600840138019128927362948a3492cf55ac3a984370876146c10586b70a425ae4b3e9051029a243c1a788151062206410884390eb2155c4b3802b0042009c00c8945147a28c410e819b138a3a944e649c78afe0b624b3d56b0ea610dc21d851b04161adc29096b92cfa41440a6890f069e2054418881910d220bc21c82110eb2155c2ac896712a2256449d894892cf10e421d8557043a27144b389c72e164f341cc49c794b254e453b49c587225c2cbd783df1389259e4ee89cf13aa24ee23a93c2921f10dc21d956b0ea659f4b5c8521127627cc29489eb270615fc4f8890f12ce27944fb8ee52b460e444e3505186de414216cc4370876146c21c956b04221d642ab814d2cfa14840158021004e006416c912112a224ec4a484052986255449a8945120619b40cd8475043e037ca1c5121886e10ec28d84392ad608443ac85572cfa5ae401580190a5229cc52a94c302962634521892d024a030c23a8fd485b310dc21d851b042210e4ab587590aae59f4b5c852113d629844a58a5d080a161ca61897f124208740cd939105b1445ea7d8a02a04f0a0c7b75021887210eca289021140e53ec53250218442066c0e74a0d8df21db43924727886e10ec924850b247103be928832d237a49440f680ef222e0ccc50683d10246409c2dc85b3028616ac2de894d13061c9c19684352362174c8da86910d624f1446680052c791c9e10e8559086a10e42b9857f14722994536819b0df21da4393974b0c8a1b849824a0da4a203bc0f690270ab2050c199832d024610d421b843908761484b5c8a0d131a24d44b3837b242a408490c849112ed2836b5c84370876148490b91ad004216cc6a6841107d60fdc1c8827d141a1b84890917105021b5290bd6b9086e10ec2908435242a48bc6a686e107d60fdc506c9571502283410e9592a22f0cb488b511b8d8a57ba88bc333021e10dc8da850b222e485c91c80430dc2603a813c02b003210dc21d814b12fe0cb4b3e8a5b021e2484813850b223648a48145027a22e409c914c0c11bdd043e21a84370876043c9145251a88a517c928833ea6f356a4af2525186de03bc1e885ab004e16e44d892511296490ca4f89eb26f2205441894a507220e6416a83f71355529611297b114bd527e21b843b0a420e3c52d94718a4e29829bcc34f2b0e1adc9bc525186de10dc21d839d074a0e341cc8a6113d61dc435d8417106a205c1a79587029a4942a2fd44501de517c4a594a5064a16f401584390876527ca38551d81820b02a52c3250b7a00ac1f88323293f057ca1f545f81de0f442ac945f07ee530c1f88a1f13620e644bf8a0314ba28d49c295772a4d517e2ac85bd005610dc21c843b14c6517c530852714b61484a38c32329f60fbc2c2545f864a16f40158439087657bc362832329f60fbc1f58a5d136225fc1cc892114be193c3b69706a36b10ec8da40ef81de13a426884350876481c196924881df10d421d9207065a10d421d80ef2451509e2ac8435087616144bb8a3d148e1414110819b2a4a048cb3f53cb8bae5c42899c6c506cd1fb61d983170fda4f8a85fc1430a0941b60f780cea0a310946a64ffb8bae583a280c1430a013f6e1c882d49e5300842d9829d04f529fe1c889cc945b175c1264a178cda28c24ded6c10101257605b85418c8a6102286c50d0a81242e0a494448a27228c2868513268a15021c8c39907221de44858a1702de5e044bd899113161dacb899427137a257250dc22300f603e250bd7812f0624d24dcc76f13711de61fb8779279526f6111807b01be03e43d588c90cda1a1c30397d49373037c336860f293d26be1ae827a9357199498443918732286c4dc8390884f10dc21d85890b162524afe8a4e8723242c1c88427018626aa213c9af01be271410f89bd0cda371c4d54391921603040db8027003203342ac85ab0b72197c5168391084e40743278a16884f16ac2dc865f018206dc21c843b14a629fc4f883e51e5229c4a7d84269e53101406f858b043e066c0e887c10f1e053ca7c8954945b06dc0138019019a517c2d585b90cbe009c984951d05ad26e61cc89b9143528a67ed82911ff526e60db890b004e0064067857f0aea16ac2dc8435087210ec3308a29135e26e44d892d7135528a62bf8575086a10e421d80c1145229c45298a4114be11d48284a29818215fc2ba821f0ab200ac0108027003228a43288a35147a28c40cd80df01ee1e943e1955b28122512514c4350876416451490bf146928a621a9059087241b421d90bf14ba11d4525490b8efe242ca38890692174f3448583f71261242e0138019036e033448593cd0b5616e438a865f07d6109e3bf8233004e16e421382d728be4c22513c3312611288e10484249437566c1cc442387ee108a50bc651148d278621a843b0292) (ReplayFast.packedGroup 6 0x1934b73410f94862a04c988a7b0c9a1c9c23a8a5481c3043cb5c80e108562734521442b836e10acb3e802b0042009c00c8945121e087421b956b087210ec28d82110eb2155c20296b9148628f45188a470b0e066c3b486f91482246450b80df2dc110aeb3e802b0042009c00c857f128a10ac51a40e1821e59f421a843b01c22434c988907126a25544ac85810c9a4b244a54907aad61d4c21b843b0a3610e410887590aae243c20286b72d7224fc4c689b52706261c4bd898b1322241c2c384750ed619b437c80df114621a4a6b49b5b26210dcab584390876146c10887590aae29745258a5f14c611d433f864d0dba4b8249fd931086a10ec2948a8113d629ea486d67d298615fc49a842b12fd0386087956b086e10ec28d843904221d642ab890f080a0534077830f036e038c10e842b01c215fc52e8a4b14be066c23a952d2872037c49040e1821e06dc077830f01c610acab584370876146c10884390eb2155c0a6890f2cfa5ae429085590a7e038453b8a71124e0e46ad18ee50722275229fca5314b22474ad18ee50722273a070c21d080a0382215c4370876146c10884392ad61d642ab84cd22421612071c1b7086e55ac21c843b0a3608443ac8557121e101435b967d2d72156401584350032255c4a8894912aa1dbc336977f127e0f2c1e894d112b215fc4a5814b240d038621a843908ea3fac0cd858708560384444888d10ce20ec3e695ff01be2434496978b138903860cd823d11be14fc3a5810d2c5650e443a80e101c6003a4c6ca610b022632087c10f1217296c472c8e51306530c90a48e594d2248c51c8a4f043e030c33680df1b8e03dc53687a3143e2184532847529ad043e087857f14da0f442c08573130628e44f98a64821f2394087839113a2242c4c189f11471043e51c890b1306043c535857f14da07f426680ef0ab226d42b98a64936b0f8c1108771061e26d4b85836f0dc25d2c0918338936b066c1f18221086a10e441c88330f92234c81081d12b2a040c722913083fb0f8c11087710ab20e04b858573107220cc51c8a650f9220bc469819b03a24f0c24b9594821f242c4c180ef0ab2043c1cc81fd11cb15fc53641fd861e0f8c21a843b0a0a0cec091836f20425554b85410f8efa15fc53681fd021e08241cf842483fb1dac534410f9216260c208857f14da0e444e880ef061e156401385b9136a0b541f283c71fba239450340ef83fa043c07789831216485ea618a5b242b29b421a843b14d264c451c89eb8c9a4b224ecd2a109a24a42077c0ef021e07f44b3496b827e51124b3c435087210ec4b3888712d6530c50f897f126a25dc4c38523095e2634c838907131625ec1cc84750ee64ad44fd906692d7259c21a8439087625ac4c88a63143a29dc52384af3262296423a92b520ce1274393496b92ce25ac291897f143a297451a993113d627624b5c967110e25ac4ee8a4312ee46d611883a5027a45c6ca4943ea00710d421d813d28ad25ae4b38887086a10ec4b5898d14c2255c09e920692d720544b38887087210ec4fb89350b0a641ca7d839907ae25aa4fbca1d086a10ecc9889d913d629744a88a710c9a04f487649eb886a10ec23a8a4b14a612bc326907509224af24ecc435087210ec393864d2006419c24e92b48e4f10dc21c843b0e4d221e21b8439087614944bf8a1d2986297451a8a6314be64c44438a4a92cf10dc21c843b0b0215fc2b98977130e26444c5993112f6221e32684750e4f4b6428592ca821f043c393852301de259c40a8a35021e1c9c07788150a4e221a4b3c10f0e4e149c29189eb0386259c06180c7124215fc2b98903086a10e4c9891471bde2474493814308ea43524b3ca35110f00ac010802700320d3c4a24815902a221c24889668e4f07f421a843908761c9c5368a1f0afe28e45328a5b12464b5c52747279472248c53495a31dca0e444e8410f83fa03bc0878a6b0e4e296c2bf8573147229b453289d913e7293ca688a6893e3248cad18a6893b30f8c4fb499da512134c94847279472401c0618922821f06dc07789f113b227cc1cc83df021e06dc01580190e4e052c1a1472787321c9c4ce8a3513d6030c490499db14e1bc43039007201245c44f28a410c462464518899d06e23bda8b8c4350876414485fc4e923c1414621a843908764b6c24892bea01310d421b84d109a6142c9595007886a10ec4d8d07720a6134c82d472787320f8c21c843b1502298450f8a4314e612bc52a892d08ea030c833410f805600644d8814b06520e94393810f09d229824d8c9b11fb710d421d920693e74f3c1cf8a61073a14944ab49d993e203bc2bf89f307220e649e78fdb073e290c4ec8a7b2b4624b27edc39f150127ce26683e3148e27ac061893093e303bc40a888712ce12444f88a430ae615fc4f989f792de0e624f9c1b7284d27c64b389f1249a20524f8c43b09a213a495049eb804e16e421a843b13d6142c7f690531bde0f7c16d839105aa40224f5c0270b7210d421b904f1fd237bc16d83df1fb6401a4e3d2b50a164aba4b3c435086e10ec944850b2509221e21b843b2082142c82247cfacfe623a286c587040e1f3c45188870a19205621b843908764a4c2859298869f10d421d90be83fb03bc21b843b0a4255ac28d96b92cfa1d4c105905112ce5ae421b843b0a3610e4ab58a550422)) (q (ReplayFast.packedGroup 6 0x19bc9984437844a5f8a21ac66d2efd109e2e496910bda1f4a1ccc77728b50e464669804869f45ec88082df23990b668bd910105ba40320fec869105e11d4c3e94d281c30fbcac4402787ba513a010d63d1199006621b843b0032146c10580e12ad61d4c2c8401981c20084a7582d903fa00840708027003210e421d834f04621644a1a8751019e64c42a783912902148c52142d98042038421a843b11ca140452d41fd804225ac0db80e1027a3f6c9528921286a566c1e88a63073228d452f822714961934015c66d306d008607085bd0b5616e42d98021129a00acaf589e114d614a452d402b81c210d421d84ff0042260c2dc85b30b5616f44a680e1005610d400c843b14b6052c09280f3a5ee436426790d680430384015801901e607f4bd0814b2b361dec1cc8591150610041048551004214940a8897f14be29744908a4b2a5a4e4451a819b2ea100860158021004e00644a8894b12920b644a241fd81c210d421d81fd12ae148c27f894a83fb038421a843b09fe07f2079c0e101e627840fe894b0a46255a0fec52528e103ceaf580e1884e03cc28781fd01c2009c21a80190876033c0db81eb0b02530cc98920714be298c326872708ea241a213c4270a1e07f407080270032033c2c08a1d14e6148c52e442781c2009c00c84270b02033a213c0f30a1e07f407080b7004e006406781b703de07ac50e94c3110e109c52f8a631242241c33680df1296641c1cc82271b8d109ec988435087643b44c582d914ee193453842d9887210ec257847512f613ac87040f38a1e07f42c480e1016e144c5208a17084e06dc0f781eb0b022874a618887147a291c4ee86f90ed60b64c8389e50732640420286bd123201cc451822712621eac0794513884e143c0fe85811486148c51a450f81c210d421d96b9084e06dc0f585812986481c4c689b5146914368e091c5091e4732215d1012c1a47020fec1fd084f5db407042d983d6079c91f41fd8b02485a087d0c309d2134493b40ef845245c2071c60f2661038607185810afe03bc08780e12cfa488c4c18a6d14720e644918ee514d1038608780ef0ae615fc2c080e10b7a16ac2dc84350b6610e421d8505066a4f3c1cc82d903fa5ae43bd86ef129a260c51c8a650d8a0f8c52789ed08ea0dcc92a41fd8afe03bc070843b086a141419a810f279e0b641cc85810b5616e421b843903f90b662d585b9086a10dc21c843b14da291c29096b91a9a109a0fec1fd0a42353416c84278cba4c1216cc42b12ed07f62de85ab0b7216cc4a6898303fa29aa087c0e1086a10ec19b850481df0d3c28640e381c6043c07782d9146a20542138a1f14ba24840618a4b08ea261a213c1b7087210ec531858507ba445a16cc10f01c616ac2dc8a351cfa249a077c10f01c616ac2dc897f298603bc51a410f81c61424070810f12ce038c29182d9125a290c061900685b3038c28682d909d21344070843508760e94c5386f124ee481c80390511e520cbc4f29179068e492216cc0e3086a10ec80491e0821f10d421d8337240d038e071967d1215038e07196b91215038e21b84390876038c52d894b14c255ac28d890f24861d6410884050aae248452e8a5f149628d411193912a5a11d44da943903362432071c0e314d6255c890893f1485038e2de802b004216ac01385b90b66006421b8439087614a44a6956b0a36243c35b8759042210144aa85570ede240c4a88949084e251423a80df0cda535c433874f0df2256416c890d061e038a077c665124d0386070891d3262249c29f891d01c21434c988927148e03bc18789191482285c3b58941147a1be449885890ab2043c51a858112ee087c0cd850f0a25043e48e80e10a1a64c44938a4701de0c3c48c8a41142e1dac4a08a3d0df216242ac84cd0a461614087900328ba46d44f283d10d7a524c9f549419262162421c843b29f615cc50e89ff146a25dc20181990df6148c10f8a4328ba55fc4f2493181be28c2493c435086e10ec493894112f6125c4c89052924f10dc21d89310e4e124483a850b20c52476070850d01de0c3ca618a1f0afe271c4e689631242249c48e8475138927364e690071495258ea6180c3018a258a4e6c0e1130e11d48038a5c938f16245208919147a25dc51a8a31142e087c0cd84af0a46037c521945d13ca10140ac87d10f9a199c462888d2ade1d1421a84372afa1a1a4e2c97b087210ec25784e925b52646285904e931729643268a5292f710d421b84390876271a4a0c49d091e261a498c435086e10ec95e850b256124ae2e58d1a920f292c2c0897a8a1b15644838151128216042bf857332620e44523897714822464c588a3d14621dac37c819b142e037c286853f8802101c53f4391872214fc4bd43918722249c495893108ea19343934391872211d439389870186262c3268990930f10dc21c843b20ba142c8334391930e29dc1c88a709283054429285890ab210e421d8a3514be221c4908a4b043e030c06f866d126a2974a7d8a1f1406298c201819929ce250249ac19b08ea380ca1c4907805600840138019087210ec48189451292241c4a589c52986287c49a8951018612bc23a9066938b252c01080190056009c4a289550a1210d421d8959326227dc326814b21d9241e01080190056009c4a28955087216042bf8573126a2564c9889510186) (q (ReplayFast.packedGroup 6 0x53b217dc21f046a1ddc1228243186e282c4f78a7914de06643b883750aea164411882fa85fb0d3440282350eee0bf432284170e7e29bc443c7070aea1cf239fd4ef057d105e17e8645057e0d3440294ef13de066c2c38805043e5edc51f80c3082d0bf6402823f04860bf4bdb904b13750bf61a6873f0332201474382fc8e7f08d42da8245048630dc5058a090b0e066c17e45b58eee1cfa17ec21f100a0afca6488390f9216d406e8407040e221c17e45b5900a08fc121823102765edc2ac904b2c0a26a217ec2bf0cde087c40294c910621ffc06e82fd048a090c11a8c370b7e16b42dd85b5127a0aec49b4887857e19bc06e88310ffe0bf41228243046a30dc0a789df0576268a1a6c245048608d461b89f9004a005c066834d134d20169e6880507aa0f644d34805848a090c11a8c37279a23f44fc464784b601ec32383b31eb9191e15f82410486096c03d8f5887770eec4a84417857e0374203824504823fe481183492a910ee606189a8869b0f644ac4235846a08fc121993325e10bee15f841d1072254c0a78ea514a1098e41887ff1072101c06e822711ea0d341034235a79a091412183b9138608d444383e3078e069c4af423592f2270c1dc82fb0b7e16b42dd85b5046a0e8449b42358716268c20b8951074626fc1b7876d11fe09fc15f823f046a090411288f1106a20dc46d88c5100a585415882630c0e574434985d51376092c33797d70fb2191c3eb480580e60dbc11288f1106a1ef4122823f1346053c0bd81230681105e11f910287734f344d342fba79a269c15f8995100a4f342df8245047e16b42dd82410b6a090c4e189a5110e1db48b08e87220645f412d82fb0502268c20b8e21107220c44d983b92c2e089435c893729ba2702443c917134d0ee615f8407048a0904121916122fa46bc12d82fb05f20ee44d19617040e1adcbcd4805857e0914121879d07920f1c4bd86f7032e069c443899f13ea29d44c7825b113620142a185631489201615f8889100a528c52b489b910e267c4bd89f507620afc12d8245047e0904121916121e645648ae93e30fde4cac40787d9113645ba443c24504860f1c0d3888712bd226e990889a910f4f3444383e3134d221e15f897d110e096c4ca497d92f6268a443c241047e43d4122824322b60f1c0d383c90dee1e741d893cd134e26544db895f06e21594110994b110e3b6401d85d5277e39624bdc2450482090c1e483c70eb25cb24bcc23f048a0cea4bbc20b0849259e1418f7292c703344ac408582c202121a5c3bb06920d2ca0349578eda62ba49ac0df2bcd247e489891107aa241248bc3d713492406112837d0e4d23f647e895f07aa269247ec3d307be25a228eca291e3e3c72015c227005512be1be98a0857f0afcb058755095e1474a57823f0b0664ccc5c993e8a3b0afc120802523120afcb05824104860c1410687550b220afcb05824104860c1406c820d0ebe5674257851d04261d6c10b8559048a090c1e7823f048228bc4b989fd122e278c2c58199043e23f451b851f08c61194a3c82b1133523f61228243079e27f42018a330b7e00a4284815928261f342ab888d11fa28ea28ec7550b225edc11f857f326664fa257c24304820afc182960b041a03643aa86690b7e08fc2d690fb12025edc2c884af0afe1472257c2bf0482090cb058755060a08342df85ad21f624042c897b701b219a411f84af0aea1476c9993091376257c48493fb138512be2d682bf0486582c2df90fb12025edc014823f0992255c98489b70b0e16b415f82410486582c3aa875b060a084c10685bf21f609141e789010b2215643af959d042e0364334851d12c6247c25791f708ea279c48d8a0112f210140ac821f03324d1447e491faf6e25f448f89e91492030c10f81591269258e502898114ce293437f886388ea218a480c7550b5a005c9c1844d295e1d6ca6c823f0486160cc9998b9261226b44db84750f090afe122823f0b5a00942dd82350482090c48089a112c6272c4eb86610ca2259cbdb81e903de25dc0db89db241644448c2916d237642cc2b08567007e040c4e9812f0f3a1ec44e482bf0f02016cb588f8092cf26842dd85ad0cc2259a4bbc96307f65eda4b5c5bb0b5a198411f824331724c224b3c23f04864c224b1c9a1047e090c4ab92f092b308fc12195ae92af16b42dd866092ab1f0c419841492a309148d7494d844601ec0bd494bb2664c223cec1b30f392526122824307e230da4a2c7712bcd25063bd86ea927f08b42c081f292631d643a983eb14460f2a413c1a10dfe0efc17987f9104d0a8e2fd82a3283d24b63498edf0d61249e02085d327ad248e00c8759313e5942490c3cb078e18fcaa8491d8736421a48cc66d0e4d243e0f5890d815253ca2ccc5992ad9242e2f785cb050a1852483c5d72199228e02088a29207653c85748e580820414451cf090889221e3b68ef3082d1a5e7a28f950d2e3ef240ac4e909a64aea267c4e509c6133c95f47d3862a51623cec24504861c4c1e74785a02a477c24e91fc8e4f1dcc3ce465d8bb219722dec667106e10522dcc66f328e5f7a2d9d82d218d16ae3bd97608aa300dc4de454fa4be40da29fd20b265247e2290c7590e79144e9609057092a4ada287c19b0ac60f7cca94501ad66512495c849720b510d6201876f086910ee3c280808873) (ReplayFast.packedGroup 6 0x1dccaf342358c9a52d2066c5651341009625c851a802f005c11a83bf12d626b44e189a7111226a200bc2350772007c1fa823f0b5a00942dd8243002e03344d5895e846b0afc1df88290772007c1e883f307f20fb44af8969046a5e444c243f3857e0efc06e88290cde007c1e8823f04860fcc50c98912c2625744d643f3857e0efc06e8829077219bc00f83d107e625b43b998912c26623c41c8869297a125c4b943f38e2a0afc06e88290cde007c1e8823f04860fcc3b998912c26623c32280b710724c2443494bd092e26a21dfc96b12110ee641485410772246c488890903320afc00f83d129560aec4978f0d10021ffc4128831077e656c37f89132f2224921dcc5411052087c1dc857d0182273a2bec3b910520afc4e195a313510ee641485410afa087c15f80dd077203dc3d187ff27921cfc4d382bb13f11cfe1fb801e877303041dc457d857e037400f83d10ee6584c4e383b88a830afc414857d0a8203740db866f003e0f440128017019a1e744e183ed134e6244b09864501861cfa3cec8290afa150410f82bf0f3a0304a9087a310c2252452b8a752a7229122a0c1b7003e0f4415f823f004a090c00b892f07da033448489130a8253ba2bec79d105215f415f88290cde0374ad19585135115f63b5801f07a20afc49289090df2159432793c71f350fce00f83d1057e286451583f313f2269c15d98811e1a11cc400857d104a538c51048299296269453e89291312087c15f801f07a220a4537879d14161bec0cc89bb0182543cba09520905324a44c482bf01ba007c1e8819b0df215944148a250eda271c4dd4829803e0f4415f83eb1376282c060950f271e20a24d2c9291296262410f8a51003e0afc4dd80c12a421e8c3ff8f0d05760fc4505494b847e090cc5c89a52986252a4d2c9d1121226a44d689a71112530c4e14889857e007c1e8876d29ea623c41c883310d2234ca9c95ff136e125c24a879d111226924e8c3f5003d273e15f95212a0e1eac50788c91f35273649e818c80d701bc03549cb8aca5c1a4e4c0c3271d271e06094f0938b4a6c24992a2938326340f949bf8166190416a49bd81be089c062951308ea03dc3a3953d0f4526d6114943303e126ce1c694be86070f3c10d83032911268e3b6865307c25c924d0c19b292a5c24b8540018002002409641fd8ac219b40fe461989f2506230bc5730b22082cacf45938c32164c30b45fd8066383a0d2c5fd034904ce999826480330064099499f803248724cdc0192b1503ee00c80fa932b0064c6d470b80321c2a0d6c0190359264600c9924931f0064c49498d803255324c5c019313d261e00c98aa93070064c564981803253fa4bfc0192f7525f600c97ec82cf00640b345f7803217da4bdc0192ba925e600c951092cb00649c3496380324fe24acc0192ac5254e00c934292a300649b342578032095a4a7c019262924f600c931282d300640b4402d803200b22e0c0190b8124ee2bb959a926f460c1429158926700fc48fc69321e1245e08186931bad241636186ee9027040c349881291ff1dacaa748fd844e107240ac4e51029226e2b0893a91131db489b4805808a41b23bec3e332951cfe11f993e88fb124423e45798e0e15e2353c0431459191e4a78e468b7f00ec75445b38efa63ea18dc2272fc5058e0b1831a8a73006417b82bf28c1105e20296e087771594ba5436d88222c121a6c5892b190d2e11d86a6869313b4c1a42fd8d7e5daa17dc3732c29098e2d990f322020a1c7a7424589d6389211ac1a12ae9080691680ed204900a67ff82db1fbd007e00f94c30469007e00f8029004a005c4b1895e803f09141218235186e00a400f88fd12d9007e0148905048a090c11a8c3712d20afc1208409279e08ccc8694090736007c4b289330c8e256a014c029048a090c11a8c37004a005c9e68909123e258a00fc235057e0bdc00f80250486005c04a9435030215d407597fd043500a69e682bf069a201410f80dd046a09141218c37080e09040148e2104020bec5058a670332162417e878f1062098a17ec24504823884533814d02a20d941c6895285f7091415f821f01ba08d41218c37080e19bc3b994c910623a1c3ff93c905f61e3c0cc841714110bee15f866f048a09047108407029a0db435b889f077609141218235186e2824502857502a250d449e4201848a09040148e21081a0afc1a68805043e037411a8243186e101c17b801f004a14dc2c3819b2ffa08043378773299220e44188207029a0db435b889f0dfe28140a8893d04625d4a100c24504820804131d88f082a1dc41b7913314f108061228243046a30dc50582bf1062208cad689ba80530afc1a68805043e03741228243046a30dc203824105fa0bec2c3819b0052282c4f78a790dfe1dc41ba86bb311e20e4100820706924582014c19b0b0e14dc15f821f01ba09141218235186e101c2df80290cde1dcca64883910621f2410387ff10464f2447a873f0696277c131814f0692227c49e92210a720e64264921e86970afc33794c910621ffc47a93c910461dcc2c380dd080e56b49c2834b13451cfe0cd8587043e0afc06e8245048608d461b84070ab258144fe89e306964e1217dc2fd069a0bec15f821f100a532441887ff279208d41228243186e1cfc50482bb136d1cfe40282bf0cde08d420bc5b50c8a)))) (q (q (ReplayFast.packedGroup 6 0x1764b00503197762ea41ba8bac80df01bc0b0845ca04b463489182df24b5408e008801b2aba035a810d339023614121e7c3fd06320f3a80ac94f127a0eba50bca1707f9350627486d485b7463c16d925a97e324f40169339031d2fa66a08bf117d20f6c5fd500980ba016c8ba5007a37e440417491cca0073ffc82150019be23a6c1758e469ff33fe49564fff892e4c0a7fcd28f21a2167c9124feba4b640c424e92529fbb610c7ee82e530d53f767f182df20013f6e8bd91cd05c646fa7ecd00d239a0bb48df4f9ba7fe479a7cbd10323ae0a447b94f95a3ca46e42cf90b09ebb39ac74d82df1c8d17e62fc86d097e30f4c1f08bf09eb34044170917e9a830f7c1f283d91a813d1673582e31d353d0680d82ed241d24a62f789289e5339ac16d8e46805356bc01482e705c243da4a5d1031296474234fc69f06753c76b258f1c9e4f46fc80682e7220123de47b9103201e0bac8ec4f1f8d8605b278ece6b2b6237c278dd17f20220b948f34f118b8a479a784c0412109282e2e8981e8603402c07691ba83f70c040fd97e116dd07ee50581fa9de705d40bc8f3c94ff085c88e4a7594fe29d275cc219041e097c198966903153ab619896691cb1252627a89489d53008c1684e7d9cfa0ab225ec4bd0a3528c6c9d8a3128493a962e985d72fa6455a743c505240e1ff273ec5fb2c49396619b81909c8b07a4bcf4e3d8d8657c2712d50d1d5a58aa321c7590c851b36913865e8c87190c3664e0f8e264542701d5a70c725d3c44440d5af4e0352535c01b14d537fe035845c9baf519c13e4dc78d32504a6e1c72f0e0e621c82a4d898bfe5892529c2b1056e0e2c52947358e5e1cd26a6c38b056d0c0e18c83029a6f103c183830900d22d2a691c06904f5293600d8a4c848b01041224d1ba61e11c2620c0652f2d305e3ba98be96b70dcc6204b4b8bfe09ea582c4f101e512862b184a0949b00445264ad58ed2272a569cadf15f20dd45694ad195da2a3c56e82fb15a12a060bc81751e9529fe7e881751e3529f681d9035092640da53dc04f2d691cd639a876494eb3f447934a0b941629d253ccd3721cd29de7e98fd9091e3f5253ac37b1a3d29ce2f08e7e8d9b1b3436485c094e316dc1914a6f8c7a1d92536c6d10ec929ae011816c94d340e436e903c94cf02bca394a658e5a1ccc3b24a63a8e60fc43314a61aaa2169c9d04a5faee60c2a52ec3e516f9295e0bc8a56935326a437186e12555296e788812e9353497436e925884cf1b7c1334711879a1c444d44a59814e24841684665986e4cdc33249af8c0626ba52bc1751e8129568628f9692f71b3c0b597a712f5294eb42847094a31dd439d4a4f809e4cfa4d4c01f04aa26a2526c01d131d09ce139802c9497079c0ef821a949329241f083df182d29266b483e517e91ed63cb87b50255291eb5183df07c22ef2522c3b128e5290e36e859287f31b7427483f92cdd290602880d0947f0144b5a46138b92184a51ec18903025e9a51dd7a701a128e64c6821a946f1c6438f91da946b095c39c4a33927a4d8a518c72d2d1128760ba8a1c945f59dc12441ff9a462d6c0ff4a2da21a460416f920a94571754b4d4a29ab924732512c1690a35288e43f852a815b02c40569352944318b498d4a1f82860cf250ec347269915563858554943342cc49991ba942f06bc0d5c1ab005925e6026817d03065e9c4bc80cf03ae510a507c5d92ca9282e1b983811a59199612a8664941310340af821a940f3b84bd14a05826a050429c4a03828664041a196690de1242618c83eb1211280616581af2a3e0c224ffc5df133d25e600b97a7009a25e406749fd8eee540a4f0c56b13c127e61188161031d27de1f5922293eb0a4436a49f38b8e4c5a133c5c704cd27c627a86d493df174ca42488b89ea222c9ea968c93db02bc10d49eb87461bc24f4d11313cf48441488f8282cf0e2c0b349e58ba2092a4f1d5e1301127863b4975493bf066437d9578883308841ea841928a127762c1943493b7261c37749ad8b8e26b435849d78dc24f12072c25b01c927564d9832293a71b742e3850b001a36224e8c5f30fad15f6348857c939f05cc2cf49c38b5218924ddc03516d526de01a82832a8126b645588ce93571a4c1a396470e86370a4d4c70d0b81268601a95df275a26824d3c2eb093a58324d2c4d10fe5268601a805b050602024c4c2a11d71192e9a8883f1016040c34996470ba64d444a4884506f6192a220c041088126160ba942a92ef142c4b68dff2c5525ce0208e2492db142c9be496b807643c24b4c5d530192576174824b0fbe1f7445e88b50d6616749e0494bae4254249e54949a6a2010471e4931a796175ca8497208deb0dfc37a492f81be19b432793f2925300fcc0846b98ba651f4b9040e38d721dbc071492588d6141a48dc5b70b521982489c7990bf921762ef86608a87004471744a1833611d4250885d10c22214254874b0a85226e0cd858701be4d1444d4911ae5e09a4b26825304aa058c4b1899a92130e244988ad506d21d444bb48898026006c057809503126162414c0452abd209631186f09003050cc8046058c0a563a3cec6930b9a1c6c31686b3119a4cac4058ddc8e7f0a9c9e945bb915239322bec5d7008613745a5454186460c9477043f9908a210445e878726450fce24f91e6877f1dac32696188773) (q (ReplayFast.packedGroup 6 0x119443c8605019a0b542db8d8e819b4c2416e92a5019a10b4c1490f721fe44448429107047618b4349888b0b3e04942134c418dba24b248bcce12d8e2cea066d3b723d244148d88917214d012e8c68331126e03341c4841f07d6310404a804b08de21e492693092b860f0c36e935d0d730cccc058331276e0c9435c4879ac3a3882066c333064a0cc41b783af068a11948da802f00964edc237980b2b1e21e45c185070a0a15cc2bf8581095a317c0669276a36b49548c68095131e1d7cb6f49c38b62270a8b4c21306111ae695d86b8a2672c6c1eb8b2c987730ec8998d2106ee2dca61cd1cf214613d48e04b05960a30e24d7c9af30e5380ea5891ce94c747448ed90a52d5a46ba4d7c4e909ca478a481d94f120613b4906493788de24da4a5d16924120a14886493794c61bc4531839f08ca11ac985918d24aa198c3ba9651276e451403287590ec224dc701947313360fc402394c32f7e602c5ff8d5119760f7c4a54937873e0e3c3698645126e26bc18390f326d646d40148c9919822cdc90b8c8c935f1b4c95889371fbe43dc8799105221a00f42f78907088655a442492bb24ba6142032c38f00ca26bc9ae941f2ca21694c4246b98d72413c30a88af108e10fc80897d922094aee92d83250666602c35c843f108a22f495d82852226588487f52bba11a45bc6f5915ca4b7496c8f246b9a21e479490891b90d261ae2956d2ad23ad4acec3391cb0dba473a16ed113230e407c8f482dd30514ac680d910f30ea3882956d01b2162070c8f291b92422222c85852a5a54a4aae8088039214d4a96c149298a537263c3aa875b2d3d0b9e80d910f05ce475a94cc03d1fbd298e53192938ef2198a948c381190949de602860f180d24ae8089105007624aa936d1033052474292ec7a12a65496e8b182852209496644590fea4a3361462e860f1b0538868f29829221d298e235918d1c4243248e0930b220260a47938a6305b118ce31997e69c4349441d7925928960ca49148e210ea61d645c197bf0cc5496623583af0cc61194ac79735170549461d7833324a2198a573ca8f15da149c5735255802a50826c7cb831b1b141c2828573099503366c6860f1b2a35640668d8e9b1b364c6ab80cd1b19494639b846508d6563c2838b82929761444a54271a31a4c2c1d7840d1c0651cc18c8341008e48a404a875f04e121e690891e5216221e48dc524d9982308c3078cc29fcb13347f252499d96601ca3f8300a453512c914524388a21ec291ccdef24724422495d105236224ac8f0523fa3d247fc248901ea09f166c2f7904e896717242598444a47337bc2488fdea3ef44248ef967523ed46cec2a8285092e45b26f0c505068204842a084ca96af40ec5ab481380ca26bc3754631b00e3b2c31885c9008211148d988452016378480f4631a3ba477c8bf91d1236247a42178631102546ce24891ff2d5646ca917d1c5201a12448e04937926e47748f29163202217b414297d8926f24dcc145229a31a011c04a855706525b7a910c20b03e127fe00b89fe93770a444dd49c787be271a488c38b1221268e2b089a291cb137c472521f874a24124cfc017133d485e11292169323007c4c8488b8082222a493c4f5124d266eb05899aa2a313d4c4b4951802e2542500d1511d05039e0738a00a43b151427b85a70916008c2d484c88f9f087c3e7521989c2590a90bc66f32b100362e3800c813f08ec04f52158ede52a2363c3df2a39047e08f86c68c6718ccc3f51f9a10a424416e8fcc926f40ec083985505ba24da8dacced32423132409c5c70766204a8c7cd591ab61aa46a84ae187062b828c6c01327b946068768cb4a2f744148f382eb202145e684290b305d63f32717c0451c5e025250bca17308925b68b691f312da481237ac6f51a420de46b34889815622228baca0514fd15ee28285070af6132a5abd1e92362441449990a6960b4dfc5ab44db89b62c1495f517198ee313c1c08b2293031da4a8a4557aeea26022aac55709ee15528adcc77309e313a08ec11d043530ee61d8b2296af2dbc1b88b56a2a302f41408e46a26f3a6c24e8df0a2670df41b88b58a2632fe41bc8be09a4f125c9364c43a2c20a248eb4bab98862eaa625cd2716f92d6e5ad8b2c9887310c1f183d518952eae5de8bab1759448624a92e091e355540e947238eda1c8c47843c5878a0d0288ed11d1e5e123c79b511d893a12447db4b3396662cd24b3d10312ce458288bc33f07e20c8a058c0b1090d43ee8428285211943d68818df723a12cc61be8371166143c6110841ca1db2f4c1f18ce4995b0f546564a03874a280a873c13d32012cce59f83d71665438609b81450059435e0a0813500594346c178cb506e23282866c1430282113250bca17196a0df459e4a1786fe0e0c59a498d931a285a863cc21162a0dcc60f45ff84b209dc05e85fe922f245c12846058c0a3882862cb37197a149c66150c39a7a0f645fa5087878a546a4a7c211016a253a583c3d307be0e04583504d87a60f7c5f54fe5898e481a2bed03f209a41142be8fe4a0db008c73d5051868256dc1914d2798b20ddc693504fa11a458cbfd916e9877313c1b98c3aa0970ff418c975c9f931dc4bf749e393c6575a25ec0411f9105960b284bc98bf318c58f852718bd410ec2a8fde832b06547ba503ba022441416e917ea06f) (ReplayFast.packedGroup 6 0x1f4c80883f323c51f4e3e98499093640723e9d20b093a40623c2d309078223da398cae51b063544387cd750c7b1dcc49a406780ce1e1231dc63b0c7a4ee4c9b46eb8bb208ec32e46c989d6428a35cc63b14dd18c69558041007a3f322a4c90b0b9639b225bc28522dd12ce1b786f08913247c8ae44278f7a253220fd9372fcd0f1620686c5244d012e235804a8773497c819431d8b025f0a16ec0431251033637181751655018ec0a91e68097018c21482dd019a012c03387850092463406b85a709110b7698580cd819a11bc03186f0836b0df41b88b5e819b0334031804b30d206d447b8a16836b0334025806330d219f4033878508de285c984961d078a1944a0186e32bb20fc40da42719f1637bc93286dd24d108ee3ba89da836b32245dd8ab31dca315a066d18d00c6012c73d86631d9a61c49b587310e56011cbdf94c3304501968c4846680c7018c032833127990256c858e6e80cb019402580670f0a018c039918d279a0e24199841f07d6602ca019309012a121cacd85450ae63a1c55e8cd31936309c64782232a090256bd48487316a1c3c69b406784e254ec80e4065a526018e0da86d306de012c039918d00c601241988335064e50c404a8a6300ce0194066846f10f245148278a4d047509c6247831c8477602c06b90230b4e4bcc318969304e101969858063a4aa46340da86d3009611bc0318065008e0ccc194944b11ee620c8a283011336294411d89bf05ba1334a1181f7090d0b7647b82dd096647a48e8879d22fd0b768888a19242508eec038785228e140416e91b309d230bc615864d23cd019623781b50da6018c0259255231a0e3c032961b0476109a138cc8f19622af466980dd077108ee1c786d3301608ec1a088f705ba26fc24484870b6e150211dd80b064a08ec1388b57096712746f78fde80cb0e3c3699883228a602c032823b11ee4cec16ec78524720c748f3423bb0160c9411d86412d26500c1f882710dd6334c3268cd684e312ccb0e423b8602602cc038ecb228e1404259893280cb1dec69b406388de06d403283330cc6011c04a806100c6620c3ba96510e7a4c04bdf942280cb012c0da918d24aa11bc032980b0c8a0e3c48d86632b4e5944361823b0052378435c8cb119362ce490b8c8e84774dac6b74065a28a263c02386d30cc61c543ba914500ca263c8c4802f300e3b2c91f904f28ee441492d8b6a836b0ebc0da8335064e01241a2804b26164eac06b85a704764634244423ba49248fa0dad18d002e0ebc1a2804b047611bc232913d2b1e09c447b82dd008e0ca4914901506021d4c3ac873b036a41544d794af090e4cecc8589170a9212dc907921123ae1e748c14549996a2b045e98ee519c912de30786dd1756476a0dad255231a005c023802d00c21b24194840d068a012c980858f0c32508cab084cd0ae606d424383b1300e48fc620892a85bb012c1d7834508de563c1389255231a0b721e1d7a9096e1d9218ec49720210b7647b8017081a1794c10834106ae0d6418e83190a92163416e806101d625444b183c30ec91526c0585070fa607e45e542ddb01623dc2c6858f0436333c0da85490ae6153416e8cd50dba48fa667d8fd273a4e0c2628cd123ee601a138c32506660c04c2e980b1b1e09c46e187770e7215fc59c8ccf0a4e33526c7d61d2b8651fc8bc4271ab7e245c3268b3f0a4e337211dc04b0cc6530c1d7840d0c66246c92a918d1ade1cdc2bf857504e2508cca084c90052602cc03934b04761ae26b7ce7b1d992d6e5ad8c4a8c97387c74084f50c950dde1bb90c698bf010c94c4b318bda441a573cc61170e0df46ab467d8cfa2ca49488c548cfb5be46b7404b88d6012c214867c926f24dc1448926926f42c490881751f29249e8ae9163211a249c8b7467d88de012c59886f10092025402c846508de012c49b80732192473480691c12396470c01e85cf088617b441f88410f061e1c46c84570a122b9c06f867d0a4e25145b7467d8c2219f46ac4b3188de012c49b98650de243221bbcb31192e0ddc59a43c5a61223dc1f79402878718fc1e183c505ad12f601e84bc94335c5448f4929807600fc7e940cd819a484a43cd01b216248448dc91e503861c6c8a840cda03a479c85980cd2375204e266942c8dd7444450c92128967602c8bc95c322f65fec2cd84b2809711ac02546b9967633642928cd2884f483c8599111125245b2025c46f009649548c6877b073e0dbc49b80730d72109c0248335012a01243bd91450dd61afc361898f3016363481192f31975109e47b8879084e2aec6608caf197219f633e89348d731b4c40986b88ceb61848884605a2f213b4ae144b3a2f245ec02091792b8645ec25993c528ee1a4c32791ba88cf39bcc85878c809711ac02542dda42242c48eb920f2036397c901423b984e183c66a40cd8386222a025c0cd0712012c49b823b00920cd49d5832728a6035c95685a7231a495404a806108ce4a6c33a40cd85ba012c49b80cd00920cd49d5832701ae4ab42d3918d08cf493416a92f2819b0ebc025893711ee0334233958f2189109e888982923cd0b761d7823b00920c9c8da423b809624dc47b846f0199012e235804a819b493443c404b866203341f5804b231a0b4416e89370712586c23788790dba1ae2066c3af068a012c1998325066224dc8c6925508de))) (q (ReplayFast.packedGroup 6 0x1cdc7668b0484874dac01441b5989606d45ad41f7819a1bc4066861b03ee0644a7594691cd211a4c8c8ec704c6090c0f696c526124cec03395dd175e316c554904f189907de06686d303ee10a433f93d3066e4eac19580152bde602c70186bf0d861b146c68c3a8cff07dc33f8429019a28a498484692676019c3e2d11b160919fe06680d32d8a57aa30fc61f018e0314550461f97fe030457241f7819a187c9e7918908d207dc97988f7267629e40338b5f1de62b9c5b78b8b0cbf2a3c5bf83e10c9e00aa0fbd1890c0e03349d180d325e2530caf585772d6a07ac0088ef303ee098c5948b27165a2c7c33f8b2083ef446cc5940cd819a07dc32f936b286a198a32fc65f03ee03341a784290f8a4f4c4f188ff05b2432433194c31d0e4acc6678f2291ff18e442e47c5885223fc1a784710cc64dac38a877729861cb42c881a5135e08243e290c91d9a35bc774801300364d04a08845d0972278c8b847c5a566472c7b8900d238247248e7906909360fe403d8aec8cbf03340fb87c5206a197a3e2c0cd03ee10a447f865e869f5ccc06940cd885207dc1e880cd02de5a5c9ef8191202a08c40918337032628240a6834f1452050c09e95c30dc224f44f1961d206231fc61f8c7715661af427284d30182074c7918fdf0f8a00d443b80ff0a2924f60c8901527be08c450481430282064c0ae98b304c624f4493c5db08990d3e06681f710a60642066c1f7019a0d3c98493d3066e0cac4938eef08e21774a26434f819a0d3c4bd93d313c628a4b0e86e31bc125ee1a780cd085207dc99d80672192472c514833727de2e245c3860f163d0d3e066842908d24cec8da8a2932323882066c1f7019a25ec1a793d3066e0cac23892b31dde380c49b96c50a0e45421a7c9e32fea600c811834e92f711a421480cd27460d3c0fb8f9b2d8a4324c9b867d145a19449c98827891a47f2066c1f7104e029c53d95f901a6278ca618a6f241e473406690b2904f034cc9b96cc85cf149c60741f7a79e07dc9ef8191202a08c4504897b104e3c9c5248141027a50444f182e720621b8c62b8ab307be03048074f27904e07dc80a93df046240d410d8191218e090a4bdc1f7104e4f7c81a8231202a086c0c890c70486198c4ee80d2904f07dc0c89919083e090a1e5c7770cc507de1e594c30cc60f2c41381f7279e47da413c3cb2986198c1e58f27045a4f3c47f801f200e23cc864882727a64e8402785a501a2006c238897b08b9209e05b94c3279e278c97882b92d6a0134c7e83391de60c645968b27163a44cc58d8653104d401e8038fdb94f63f6a793c41f27464bc4b5a804d06850f2e9e788ff07961ddc8d9922101a629244798f2727a650442f0801108e219842d792270d9e1172793c9e305ce1b8c62b8b2b177605e41ef8f7294933c9c9e9941100a62922910c3cb279e16d406991f791ee4bcc9e991f6a3670f2c20f93cf0b6a46248d980d321924f4c9798e6f00cd46ce06988f6a313401c8df91cd27460bb480643cb8cc60f2a811c6e3199f05e45954a49a37e472c85193ef201a470461c85c9199d0f2e9e783cb1492460c9e9832f14f24acc2d28e0311e64d649e9847101a6432422e946525e6019c00d91892045380e70191cf235a4704c128f7094930f2c9e791b313c64f4c910980b149148864f193d3279e141c2b980d325e647de7ec8e6f236b019c86451b3948e475c85280cd237d0f2e1e5991923074bc4ab988f687974f3c1e58a4930164f4c1a14a4994923dcc8df91db0dc250f21e5d3cf326e034c1e593d32756141428380132d16019c8648e20a2a34acc4d78c769b1f4fc46c74243a5e2090c47b50f9a56630b26c7cd8f08e101be0378470a18f4f4c02980d708e216940374243a02a090c0c8504f81be271a81bc1612b1e510413d423b8bb218e411d9600a06b083c10c8192927b28a48bd95c30dc213a40a18c768487090c02680a72c9e24f49b05015841a521a7cac32d11ed3d367a78def1ee93a1e06380c515312a9e5428ab307022a9a736cef327dd38be36a8f4e924f38849798db11de60cac37089271655388680693ef239a3104176832b237d378659581791ac12db61f083d316d9363e3b281a50da135ce8f391d105da40426b5c0090881249e9da8287124d35867c08f4f05d63c8a69fc03700f9334617182e921f1333e0e189729883428c8e091cf0b3e46b25bac64f17490b6e16d912c96bf29443ac95f096af5bac6ab4b2582320c8a511c07b044626e235ac8450dba288a357c6b50b2a1aba579d5d3265e12aa53cc05301ad29de41b88c50c9e1a0a537d6e92d5d0f2e47b9037005106ae1e483cb059606aa4c7c98f1a7e0f746b94a6395e62a442938af88b2f172c14285ef0b2d078e02381e303b6557a50cca191aa529365268a630a46149c5b94a6396f614946b34a4d9ad62dd42948d60946314a45924a1996de149c6ac49db89d2134c94449bf9492335c65883e31795263e5f78bf892670844910465fb26e176451887330cbd190e3af86428c071fcc853411d8082520a08cc119023906fe3018a65037d23fe20688f31d05136e11388fe809738bc02540f3b11203cc27984da8a9f1dec7a643b9a4be153c1dc848d206924ae53b8a79092e127486a49298b96545a48fc6b90909245eb4585b7318521e691f86dd300d1f4e9f395d287e7) (q (ReplayFast.packedGroup 6 0x44c62f6956897df0e8c5f7500799d63b2c8035031a0625ea285fce97050a391a826d1e5216248442cf91b89d97134c85f4731a3ca5834887463d8c7a1cc48268ecb247e21e40e194772021446e2748e88a19f42146fb90a696ef13fc88c84ca96e3433c0b98f9896c30e840a54b55a7663dd2587d11322de0a0c7c144358a522dc45bb8b0f16c210d45aa4b6985ce2c32587cb69161d41de83b830aa2335ee42834b7990760c6a5b4cb6916f11ed63da80809a37346ca3c51178a720c122bdd0210af543e65dd80c3156543463a993e893b708c43bb959893b3276c4ec4c4b98662aac6278c4b18e9431e74e859f1d0130c66688c610cde30c2675cceb247e134c8f05077940a537a836d3a7061541a62c08506a09f0ca4c85504da01e474424891d2933b33ac4ce5031a6764ea279dc03700823cea812c6dd0d59032e62f926d305244240658fdea04744148f282911ee9401e889982923d13f260e18ff69f3758348ee4f279fbe1fcc8084eef84d20ac2734c63123b6475c8e896ab235d389e79e8f751ede222c7c14af59b2e2bd46b1802b1b4504561838951060a1d7c3ad8539022a5eca710c5390611383e886920905223df221ac6bb0869380e5f3913e9bc305ccc154dc79c4e1754128962312d1046608c869a8a431d4c2904d8f950652d269ec4c3282641b4b9541318cde04c2675d07709a213a424892da95b35a342e995b28d3b34f4675869d04420f5456c8d449a7b358c6778d3d2e9a357256cd4b50cde19b467e4aa195be2a841ea8ad89adf1754b3082509a431b74c094cd1975e3134c268c6097cf2f9c7fa4ccfad125092625c227189532e612b873c9817304c5fa8aa10056302a638c7072481304648385d50b964b1a40acbd70d3b2fd46098bff181616e460844cf899e15ac2b48c64899f2ef42b38bae8793133c1e443c79dc25e8c1e343c9902a4b0c26892e4878f0f241e3869d26f5312e33794b4987f183c3414c3ba58241e424892dc982f0044c754c0f818603d231ecbf518262a8431e8c0a97f313146e385752eed0b9e1738c1497df0e940254be7892245225f0c38d0095281e503965696fb124424e92de96db034c0a281e114752d7e9e88fa7093e3caa5adc2b3017d2c8e58990308deb1bd48ad4b1fa09a5fa45f94b13a2620dfc1b88be695cf47348e09101134e4032570c23129b525260818948954f0ff41968e0e93db326c66a8375196102ae05589ec951718aca674a5daf4e53ca4c7ca5d131e2c2252ec3df14b929e659b8cbb0a52330a524cd0b05763522516d1c1201a126c8e4423b84762a9a50bcd3306e6359a1bdc37b070234820e4c1c918111806300801b1cf5265e6ad8d2f06e62e2a4c9cb0106e62f024c7c3e11625261e7438baf01822aa24bdc71b1989253e8ed91d90e32475234fc69f029924f624e8fa490ef041c7ef4865a16642441728fcc80cb02cc032413382664d5a404c845117a36d23d6c0c106db0db45f08b0906f62fe2380c217129d1bce55c8ac107022a1a309d6d31671166622185990c251bae931810722510b6e16d8cd120491afe39b850687b72db45be83db16c11a5688b83428cff0c8cb2b91188c5315fc3a0461ba2662c722abcbff1aa20f546a143b781863f221c1cc711646149c63b4377a2e261b45b983831acd08ee11d837d15c108ee546837f1529053619d8a8b068501c60388556819b2fbc4c7405380a6504205fc0bf0c8a03340a6877b002e08ec9e985df076e153cb7293ed0de6261c31c842913c634dc6108c2b154a3074337853b06ee064478c94ea8a77089ca5a43b788d208ee0a686f1029a005c05f8645019a176430d8429076e0644a348e69323208ec3319773060e098ca618c2118562a946118ba7183a14563b99528876f053405f84290bb2181c00b834f019a198c9c497731316305c1bb922f0d7d053605f814d2d2e4f7c0c89015206a08c4a348a09083e057448d86630eee0e64a1a872b27ea363a0a6c0cd029a4f4c1db89e321f10ede234814d819a10a450b80bf069e198c12191c1201a48bc24d8ee90aea472205fc67f0de219fc05f93d313c6033487c410ba1a2611a05fc67f019a11c422784290dd65a5c9ef8191202a40d4118946914125194863806b029a61bcbd58993132e30846158aa51846309460f8c29061610043b982270b1619b406f95ab09561af460e886510d621844338877101220ec3d687cd117e1d3c28a82ff299203dc04c83b72c320efc31486950a76042c02d80bf001e1c02375c67f019a1bc42148243142e4704c3486eb239923feb5e8c2a8cff11a430380cd085219fc30d88ff032251a4c8c8e6904c630846158c23154a30943b982270cda037c34388c90f5604f407b80c3174d23fe214867f0c0e033447f911b06ed23fe21491cd23821afcc3486eb8932123c06991c9238a15dc9cf46bf957632bc6608ef7197119fe21480cd0cfe05bcb4b93df032240541189469141264640ae98b304c630b46108c1f18520dd48af8f712382440429189a08cff03342148a17326e47348e0824330d2123c9c991c484872aec59b8cc3184607de6608a231971033606686f108d2033437880cd03ee005c1a7867f032253acc8c823b048519fe06681f7069e005c21485d90ef61bac9c486631cfe0f1433f99191cda602cb9a8b81187648ba33fc02905b2) (ReplayFast.packedGroup 6 0x2c224aec3a310490e0e518838292a3085cbad492f88d211ac15b492d851e440a488c1731ee522c695186dd254d226e0c2804d02fe04f406a4879a41a482436e9150902b1e6400480808f3b5e74bd6934132811cae2e588b10c2910d638d84348e231dac497470b85124972380c7772f7d1a7600b89108c7b0b8c3ce43ed87da39422fbcf1d2001160e1c58be08607103418140e38b12038a2bec21f29c11556385855489a31cb46e1445b89d6261221ac5cd12b90fe610f889a86cb174c49642fb988646fa129c0df2a9104e630e85c0822b118c28f40e787a62fb2037c03b145d014e26b9268805f00bc0378dd31236198c00b8777073208c402985df27a611ac65c946b1cfe4f9499a976517f5014e01786630eee221c77489dd01a608c4a1a8399281201bc20f8dd30e2a246c3228017022a050409a805331c204e40c3808908ca4acc19d802d2bfa094c18c80e7035e1b44bb287111cfd094e53686cb13b104e648d8663005e50d444398e100de014c77489dd01a60e64a04841f0c8a02fc238836f06520e349879479027241dc3348cd119d621e463b41399dd2198c32285b90d3a0bea08ad80b13661bd408a80730c790456ca68a5e80df198c6e9891b002e0e84bc2809303224fd40498777286a58cc395806e82232c7cbf540cb8e020da2017d3cd08b6374c48d86630c8a005c0178053083e012cb9980d30eee221c65c8ee9017e0ebc0658c1728524d2c22e40cb9822221c3bb84cd2f7e15fc09c870909fe3b3426585090222408c7078c5f088a212442287a110fe032c58f913f0a5504466228c4d18b631840158aa8805f116c6e9891b0cc6005c01785d90bee11a42318e7f04ae530c088832f054e094c14e81150eee221c8e2873d2852305cbce814b0b1e2894075816326721b4405e8e811d263a3491889768223198c22d802f002e246c9c494c301a6374c2ec8e7f08c611a444391c52852044417dc029200d044606985d91cfe09fc6e9891b0cc61914088899f0052205465d8f270227030c55e411181a61c5410982172eca146c28a861f0afa2da41ef8a4c805f116c6e9891b0cc6191400b8777110e32e4774802f0bc20cbcbf28253066a39fc12b91c5266e1cf4a1485590b06163c60b979d029629a40898111021e0bec20683652ea50bee069836d03f65b3c4ce86cb07be10d2017c663110e3ba400b8dd308b61ddc65c891b0c8a5ccc069802f008e119417d979d2852608cbee814b06de044ca0b94730052401c4a342fb910e1ddcbdf857f2d2a04e43ac84ff0416147c265402f81a6198c4438ee9002e374c22d8777197209fc48d864508e2353415b82b106de0ca412c941d28ce5a1428482fb2f3a50a40178ceb09a23b2c8f442fb81a61ddcbdf857f0e120bec7668b1f227e456c56842fb81a63b3464c8caf19862cdcbf582fa83572b042948a86805f034c33187150c8a005c1fc894728e6187c1d887090afa06ac87e802f12a21b5482995f520b525467f68fe11c4a380a1fcc0d307f25b3c4a3469d8c725df4a8d445ba79a116a2abcc6717662aac63a8c7701be19b43b7958288b7198c3bb8557083e116c6e983af00961034a6180d30d3a1784a0893d30cc2004491386cf08b91a76a6187770c8a0d04c109221063251e442e9735301614546238c6717662aac6278315293116e66198c5d18e631d463385b9189d1996ae090508aaf116c1b78dd30cc6191400b839b29861ddc44380d312a2178414c82a7064e5dcc73f8257238a0c1c332873d285a1564c058e690d3a155a4a8c6630eee116c1c58dd31236005c1a089510bbe198473f91c5140e11345fd840b2eca489c10892290da1254622d839b0cc65cd41a088872f46481ca6180d304fe0dbc32289470c3e404436a8fde928f334c6638cb10cda363a1fcc61f0afa251c87e90050daa2f9c1fc8ff08a2b145455e4711ac96421c9174515998e32c466998330055116e1a1845b261602fa22dcdd3002e198c1a185e104ae39fc19e891b0c8a094ca6187772f7e221c22697a3240e116cb348e6d16e62e4c5868b9717022ce43b8850e88b74f3c129844d08b650c44a892b31ace30546c28da51a12145457c445ba79e11c4a9b845b14d21c4418f81af12f929a60698a6d135260cc861861f160e29a2536cd671b4a2be46cd86cb0055134627484d1020e4532037c06f2d2e40d42fb8a6c9973177ca488cb894bf4f9423895fb1bfd0d961348365042e297a443c777110d40ce81986d51fc50e561ca94daa4bb1b7c4f945398a720c264b18308a49344bcb069268a483023c91cc089005948c61e492311d26134c74e426393c651341314be597ca30541ba8bf4a45f19e43b250798ea65f0222ec45d08e13fbe82f90791fde54c4799406f846201bc0c951f788d652440c84c7f88d647da518ca3118fe14945954a318a4628c28e9c21f01864fca5fdc01500aa5f425fbd79317e5109e8e98bf717f508163b9841d095e20d41028426a453117c28d5221881a0d6491351fd939220e28fbc4690561135626a84ed254147860b98f22a3a7158c2b68d6c97ef15845fb51c58eee095cbdf51b5846206328d9c2312bf5462622f958ea2e34c7c80d5151a2a248228adcd591b2200ac6bd51519efa4434a9891eea27f475c36e91daa2773e0c36e8f7ea267045c5124c119822241c89f85c72275)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f1c28a876f17922a6c3af8bd517861934aa5844f15e5307e3428bc91536037c3af80f70f462f0c43096fe978714542918bcc8d0b2c043428bc317952fde06f822317ed1a165e8851516022f243348bc71536088c06f868517aa5e3c5e28bf7870244d4588d4b510721eac43496d901ed1a165808bc9178e14545e8876f0cd2193434288c9119607f441d8bcf226a2c425e1c5290a2b2f4c5e88515228a2f4a588d6f3178914565888bc91602188c5d38a9b00f6088c303866901be4ef43d187ab10c22324254868308de11a40698bc7091e1452588c6230c0e2a6c5e4846f017e0dbc1d58ef7178927febc28ba693bb209405f499d809602fa4a3c3d12c120fac5e1491b866623da479c409081a23ca43cc98b14a10b2631682c8901f498cc149128897b0b7425e480da6f254923dad1c11ff6440232ac5cd101a203c40588b50b46233432a86cd8c121ab232ec2ab13cd18e614f89e68c2f15cc25c86170b221d64b9b4635807609321a9c03506a518ce199904e81d7109c0758757078a18ccab2938301a518ce07582190ec20f1422f851f08d602f412c863327a617dca3c8e971b7e391c61485ef1376172c29389b68c6703ac1e280bd04b20e8c3198c7e81d703ac213c469078903ae014846b0789018603080ea80530d3c014435d9ca23dfa13bd1b91ede0a4487f4257884e2fda0dfd0b105223cf2014c029074a251a014c029073e2772014c3c510ba198c3bb9227298618e46e9891b08be177c12b836f0c8a00a41e8936b0662164497a820d13fe06fc13b9479186218d4743901f1fbe406c6908ff684ef0d7413b463598563084c4a8c24837f240c19892f5064a0f4433194c30c8a09fc1c583a3056206fc36680590a1218d48fc8cb90f6a071432e8f2302e626723dac7b502e63d3c7b78f7f0b964d223dac7b522762c4232ec0c72982407c791981b202518d613f890325ea530c43c8635298234fc12487e1110214b429586dd0cba44ea31ad65d17822c045e89217177d00a61e286630eee217431c86351ba6177cc188645002e4714017942d089a0e8c1c78341002234dc72a9479005230ac6108b15183a485c60f46c19fbe3c8c148901a84af0ccc017914531061dec3b286c1078a095c3314b57a9423d320e6c21f01860732537cb570ca637fa47fca6f11fd39460b990b084af3c642ef825680ff01fca068e4c8c7f18fc16a4e2fa03e12748f44ccf82aa333a712c10723cd380ec9c96ec9bff19446b84dc389ee11320dfd7a5037e09f26cdd5bf1b2a193c6c84d8f97a215a46694d4d9ed23d5c7da8f492c523f1269fd0851e9e444cc0e91069a6b00348854d1bad6e32ca598c8d7119e1f8c3c393731662185228bc51708e115ee2838a4b02d215ea51bc71d146e484a675d20b0e364832668cca3196d333e4cf81731255331e2e685c5242132e67be9209241a42bcc0d91ee99633c940768f929933019c088415b82b644aa3a4c7490dc9316e7f2833e989717449b88db8988f1c2461dc7770e75299e47b8a670051267e88e899e8c973a0c3258e9c8a2730ec8358512988b18b45f34c439cfa0ada60dcd691a6a0dd46d44bfb9a5236141ba8d5097f33a949d8483d8ca241ea12bc01f04ae20f2568cad11f012fd6c9e8f11258e17349624bed891e3fea5f3c5cd0cb64d7c9a84be1806e57cc69f454dabb24732058c54d01612df65be8497256d2e4e801929c8f17174c3c54b8d88d20ada538d0ed07c20f7c60d43c1878229c4ba14b698dfe2e3258fc5c72a692c2650591110b8a443a583d6231a492b7e8f392132376222c8594ad5a3ce1b548884a27944e4bca568cf611ee63e0c31e8f6e9553126424790e2933f3e9c7d08515892e3caa1e2c3c50a2a0aac152827f0c8a0e6c1d1802f07a20cccc058a4d14be1b744cf8d6715f236940158d9a94db297c36e8a4c94d361dc8874a5fa21e1b548f24a4da3d21b548894a3181a6079c51d4a2f9e523a12366cdd312365dcc3688a648a2b267c33183c5074600bc1fd833307e20c94366839b01a600bc39b827f0c8a614c2dc85150c3e3f3480f900b139e404243bc8772021267e1e28663074600bc1998a2e8d9b0f141d18633866200ba300cd671ad22b7c6b18ad517e916e67178f748aaf155c88290a7269246c22abc6d5133e444a1e2c5b908de155c1c785b90d9a005c37386e9078a262c2ec864506de28c430083352ee639fc9dc8d371d123a7432384e9189518062ab85b90dce1ba41e287150da618043194a318aae005c2dc898b2e6a0ccc38046cd8b721024319465d82e642d21e2c5d90da61974aac86cd2c0218dc1e2840b017a3a2411c842d1d3a36fc7358e8f09d2174c02d966f006e028441f88450f0222f407e83232c423a022dcc557074a16e2300ce891d3a51dc70f45b98aae19141b7838f073e012c331877508e2620c8a2961f2ca2069498786c320da530c1a7845d0c02004400e94111a3630c4766923f0aea15fc5fc8ecb0b7128be3998506940f044493649e7830e012a0d5c1ab1579155e2ab89478cc650d4399c737005d155e4ee83af081a0d14025866306de191401783d106621ccc1f883330e6e1cb41fd83250a0e602c66780d330ae251c6058a6d0aae187ca6086dd13ce3fd24eed739005d267e36a9259210926765bf8b8716de00ac5474985885a10bc957497d9506) (ReplayFast.packedGroup 6 0x71c09549c18baa00d4146937293333934b1b85270585172e2e5829100ba0d4a4c9c18729ed25868ba830a92bf35ac5f0471f8e3e30224a3c5451cdd09160b9824491970a9c9d1489183ce292c0c0955e90f328f48c647ef89d637d43ced34702550fa6b1f83b30fde20b41f4472da98a0c6a375c09d1bca22eca974695803e21e2342c05b05060d4a00ec017002a00746e289c08cf31ff46c18d751b0a2b945118c5c8c6b437455490d909264352317d8530aad16b685d848f216d144ea1487030e710fee448844687734fb439c430d807659e431a4271807600d479141b184fe012c4f14113ac8222ecc3d40fb822632ea012c0eb0bb21bc433187770e6650bc4ce86630eee176437887330b22083c017871507f6034c2ef85e10b86169413f80250cf212bc95982af135e29942328dd7068a0d8452f8a4d264e1abc4058b3118be001c8d8402584fe198c3bb85d90de21ccc2c8820b005e0f44a17842907f6034c2ef85e10c8a00940d8847100e6022c048830d01f6133431740fb8c8a177c2ec86f108521ddca17802f07a2164410585a7090a11c4039830d041a08242f085ad0b521a54b9a8b77024603ecac783f1016a0ae413883b90a260db456796cf0dc6352c34242718de207ec81982710dd62fcc6028bfd00562a7a375c0c10da32b7456b8ae916d22baa138c6f104e2330a34ac5e10c5f5eb4bd1833e861b13fc1e4851b18162bd46bf819b0ac6527453141b18bb217840d840258bb2178401281b188ca12ba012c6630eee176437887330b220824b94933b04fe083c106820b005e0fec2ef85e10b5216940d884cd2e6a0094196862f14ca0c34368462f8bb21bc433185df26761ddc399859104161c5421483fb01a617842e1875f06d24acc52f8a4d0d5e2354598888118be14d481d862f238106c633197291cf6008c00981b10e5a1ddca178d3d0f3a563c34a4685843e0304a4d42718de25b3c375827109ca49222ddcf8b0dc65b421b1c36302310fee2ef83c50cc6176437883fb005d12be15b80be884b43fc813915c877f06549db8e2712e64e621d5d8bf1e3d0e9e06e8998813f2f4404f8b0115360eac5e28227178e08c41d383bf0c9a2f544fe8bcf17924ef423a87a310c252f21dfc3ab178a1dcc1df95d317910efe54d83ab178a089c1d388c90f564ef45e443ab875619b45e443ab813e2c04b8283ab013e2c041df860f174e024c2dd43bf8ede027c580877f178e08c41d38a9b0d0e232446087ab10d2234c07a942f17921564a5e8475092e2f3c4fe8bd51196251c21243ab877e2f4c34283ab178a027c580895f12c212bc8e54961877e2f4c5e8809f1602183c4ff495f813e2c04342814308de0642257c37f13fd0efe1df84af174e188c4af43bf97a20eac5e2877315360e9c1df495f8de21a164af868517a5257e04f8b0115360eac5e2822717a20dbcbf18837118a0e645ea8bc70c9a30fc1d08ba68d0b027c1d28b00895f0eac5e2809f16020dbc1b88bc1095e0dfc5e944af8d8a486c8258a028757027c58097050756027ca7c8b008757027c58083ab07322f521d5cba717a22f1c3268c3f2de623245e781fd17910e9e04f8b0100e612bc342819107322f544af83ab074e5bcc5e98ba7179e2f1c5e8992d1791257e04f8b0100e612bcbbd895f17a612bc04f8b0107322f545e2876d1536089c039868503220dbc5d3841d106e23145e38bd10c9a30fa4afc09f160201ccc808685895e027c0a18b00895f01cc342809f16022f2c4659697017e2f3429184ae91972f541b78bd10ed6027c5808a9b178e2f2432695d3119620ec18d839d17891a165e88073013e2c0454d87770d0a2e9ca178575017e2f1c5e48bcf06de037c3368475095221ac430883b117e0c6c90a8bc507562f4a342c0730b772f2c04f8b010d0a0eb45e985230b762f3247ec47529791a1604f8b012d2e2f3434288fd0c462f4a47ec52317951a165e5809f16025a5c5e685230de22f4a2ddc09f2ece2c022d5c44f0a31151e349810314b514561be841c840f20944ce409f813e2f34293820717a60e8c10384af904a2f4a203c6c50b55081e54d8ba700f6081c5e2837d17a22a6c5e28773077f24d45e44207840e1a145e94207979208cc1d48ba717a22a6c119822300f6037c07c87a30f56218446494bd178e11d45e789fd17aa1dac32695d2813f14544af868517a61dec3618bd115362f2406f809f081e1d944918bd50ed6081c11983a9178e2e9c32687d31435081e5e8895f0d0a2f4c28a877b0d86027c207876512462f543b58a9b1792037c111816f178a12bc5d39759132608d45e3409f97a21a145e98a9b179219b406f858b04461b0c4b08bbf080e0efc5e28773095e2e9c2d5836f072e23f4ad289351dee52d45e0883900ea01dc2e2862d029e21a410384ab013e16ea1dfc51517922a6c361877b12be1024acd8765178e248c5ea864d0ed60efc57988c9089e07f428c8547179d1a165e88685178a2f245e3866d17ee2a6a11ac66d04691a162148a9b1792288c1cd8ba68a2b2f443428bc90eaa19a428a876f285e2f1c4fd8bcb073215cc5ea8bcf0c9a07f4ac849fb8d0a1d545e38231285e14543b78bc915361d7c6108bc30aea5f34aa58bcf089e118c22f847515e6307c32289fb16fa1b7495c4c1f8d0a308454d8c1f044e50245e24c218d0a)) (q (ReplayFast.packedGroup 6 0x1734501882521de492c93c803302e60d8c3709954853302948fd8493091e4b048a7846b1f7e50b42668645138a0a64877803302e64bac3a085cd0e360d341b1832724950d8e08186931e2d0d369758fbf21de05cc93c86f103221b845d242998926123c960846b1f7e117c968805d285a133427d92eb25c6173438d86910a160e443c1886d08a611d425840a5a3f6123c05291e482cb06dc069412182061a4c3f6410d820a140c6da40a5814a11ac7bf40a5a3f6123c24b87a91dfe47ec24784970f5201440908e39216a422c11f85e33096117c87590df0a160434860832702ca1464512851b0ea61d643af80a5014e028c105832b06c505968fb86f1219605e45cd410d88be437c02e984b21d6142ca1684cd0bc608fc85a85cd1c7201448fd810d12ee58e4228908f10de2334426845308ea059414c86d32c41059625d8164853347ec31585cd047a612c87586910862117c86f942d099a58e443885a30bce142c02882991c7228c214cc5e3047e08442aa8dab0dc2432c14c96da82cb14649a58a250a3605943a98759014a029c10585391b11048659985e30242117c8a14121891e125c3d48b330bc6455427680730b52170c598914b09ee0d343498121223d0d3603996cb22aa13b45a0836f00ba00cc31584310a621b6c090911f047a040c9a6930d0f624f643c187d70f0223542f985f108f21acc229871706990486b658b410242131cbd19189147e1502298c4ed0d62131c28498ef0a611ac6276911f0d62040c2814b4183221bc42dd8b96966345542768b309667123c24b87a900a211346e1845f099a2ccc8a58b3122852cce22f80511b8600cc59992cf25a605cc2e6869124321b845a0926b11aa36d41989294966701446e1844d099a480c598c105006605cc285924302591ea67f887a9285a11acc25949108be133479a90731fae418484081050a1611443d8930c951b134cc024a898fbe22f43f0803f0d222d0452d4a5d8dfe2cc252cc0370a9514561128514930b064c5b643078c460c1a31fc63f29d11d3e3bb874e897b10f425e430988622612120c27b0b6209042d2830904e916662e2859884c709fc13140cbaeea032a29cc0170a71237e2e390248f83064c52e474f8e0e3812340c4050ed21aec3a744a981be066c23a81cd0f82218444284a90e96237a16ac0ab05a90c1e1d686f08273188409c42f1843a087c1108a8c8577296431185d91cfe2a2439b82bb08d210a4a61943501a626bc65d8d85170235441c082d885771cdc1e885d92ee639fc3038645048e0a74a168337060e614c6c18cbb19e63614337876f05e21a0415d88c11a861fdca02861f05e92a2652c8623005d29660758a4988de02fa51bc27f0095280650087730eda364a500cd570ed6356a4c1c4cd240e13269c585450b6e05542649681023525e60128e7e92cb09fc9e9494f85261b8c0bc940e849b0a4402e803506a60934a9887d90a4e632a490c179051a0d4a3add3b9017d1a8e02296f080db034c807406984b202f4adc806900da292a290d2b30d95145e36e8cc289bf387c26f8e9289b30134068425581a6075c197833704aa248452c833503d61484c5d8149285a50044d788271a9235a466b83d309b109560c9833503ae078409e8a0104aa04dc0a4832f066e005c0268983043625e44a78965005a0a7414d82691c4214e4535875f0eb61a8ca168516940320a405f4521866a0cdc0f586630a4257c4017494f826e07840eb8193009a260c4bc8965222d209e4a78a3719d513668be91d123b647542778a4889af1264413405389ae014c93e44d789ae49cc26e926289af135c26c926087b70f6c5994979a5f65e5cc93899a8ec345847b9805b1ee647648e8875d8b9e154239ec5e321991bbe4bc819383261cf419b8e470dde3824b278e89121e3d7474e87011d363a3c2748bec8eaf0aac025473d9d3a1cf40c9911a8e7b02dc0c982bd1d1202f439e8e472c9e3a742e98e811d0a39ac349863d1d36198c19a87151d061acc1a38ede8e7b064c74482470e021b52377c0b703260af474486ef0e7a391c0218e9d1d023a542778e7912621f7c24688bd1d1e25a4c62871d1d091cf674a80b703260af43ae8757066a0cdc39e8e832c9e02f4205840d1d3a3a047358e85068e0ecc38e8d1c8ddf09fc05b8193057a02f43ae8757081a1d84380948f066a1ce43778e9d1d023a5474d8e83068e1c643708d388e0309fc380419383262a22380c64713ce28020c9c193017a13f4b3d942d217d064e0268b7d174e2efc3808219041e11ac19981928e031d74205875708123a145d5873b0e0251aa5dfc13d174f2df42068409009611a4b0f83af017d2df62358b7d08d202f412c833505612df623580bd04b211a415a4b69a21a4064175920a96630684ab84b258b3616541498d2a9603010409793d5088d2bd6095946f2c412ba60c8991501dd07d61d28556834708a400b81f503f24f9405281a3008a48e22abc6f108de439a1dfd3b7077e155a56bc0512de12aa613f80be9537174c3594a6582e6486242ec6e123b506b60d684c8879b18dc42e436384360f341b187648a9300ec142854894c709ec2d88b2494bf4cbc90a4a5b8d2257da526c77308020dd435d9611063528f610b8b6d14760114a6f4a03af0a50b24f7c4f513dd27fe2ed990293f7070c04f44e789ce) (q (ReplayFast.packedGroup 6 0x1fc4097442d8dba2bd21dad1db235e25248e8434b881604447424273854a012c0c4818102de03acb3482a527a62fd4024800306620c9c19a823f069609ccc058a3b144e35cc444942b011203f4016434b831206041d2816f054a012406b85a727a659a40758003064e0cd41a5980b184e3354826860f19a50d2e1d2816f275e1414139904d14764934b87806684e7431c74440ed8d2602563c5968c80ff070c742406580ba01fa001c0eb0005001636e90b48007000c19a90b280070cd485a85310e360d2c002800309d201862e686b328ea23ea001c33500063f32002c06100060cd485a8531064e01947e98fcf000a4cec7e5406581da01941a580610a62140c19a90b506620c9c04a81c99cde642ca0140959d121c6c04a9095093e0fa41d9863d21b206dc75a84cd28ae03f42a298c3077a16143bb869880cb08f41a58003066a42d4298871b0b9a191419880570bc6001422f942d08d2133435988cd119e22f4436878700ca425c84f842f2c721b742f686110b46426c3248dc303f21d040e4909c80cb0cd485a85cd069614c438d942d099a1acc466886d0bc6015c0308331064e08fc0598e6f08ce019429b8de7215a12fc2608273286d03b61a58061066a42d4298832701da42dc38d85cd08be42e4234842f218217b4a0a933b21250d2e19a90b5064e1a4c850406180060cd485a85310e36140c2e68645064e0184495834b0b3a1a4c32d8fcf217642dc45c803d108e5c621a5c3350c8a000c030892b216a14c438d85030b9a0d2c35988d511a2211c45a865b0c563f5447d90d486970cd403090a7066a17c204ad0b70d624252030c003066a42d4298871b0a06190434980610c5642d42e6942d099a1acc46888b50cb6125c7e64061866a42aa002c8130c79000e19a90b50a620c9c22888cb012a0cd485a85310a060c9c00180a50b5a29ec349871b0b9a001486a9095233e0ecc346834b116623343668656800b123c85540038c6a156404a804f066a42d4298871b0a0617341938a7b0d1e000cc3d86b1116622e471190b72656211cb478f3f054a42ec470887905ee568403081df1121000e70e9093213242542168693047a1c6c2e6862b1bca19549b488b3116e17a42f5884b117a1acc35684dd0db2182c30485990006001400384811f1e10141da88a52ead1ac638d85cd0c5a61ec459868da656202c346468fa182439484f83b314411a363498ddc8c6b0cc404a8335216a14c428183270c6a1146a1684cd14f6114231ac6450e8242d438d86351989178602794b6812b0cd485a86410d260c9c19880950bc214c438d85cd0d1a1a3c31e86b31c36233443684c92136379c29b939e8d1f0cd485a84e9066a0cc429885e1064e0254320868d285a3a244c1468da85a42d4322874130a61c6c31e8d87213a126484a4641866a0c9c85045f189d242d22f0c327066202542668531066a42d4228c4512141025632080952cc9155643c80d08a830a940254539885e2742298c331066a4292281c3350662429419a82ed0a0629ec7e6450386620cd485282e3212112ee7cc82e31ec912d67a58f931f8e222c7d344a5ae4e200a23cd6670c9e1dac9e342ff8cde0bfa22bc7450e91114631e90908873115c85385a70b8613a422885e1216610e446a88472cde5a3421f92ff1e7a18c424c90ab215e4e2c23290ad001a42a221cc4510bc242cc36e8457214e13a42e1843888a31b7422b90a709d2421470a88410f0e242c846845113ea3cf222bc5e3216a1b74842845f08d642a479e84558bda26ea228c455210a010c21e980b1c2a21243f193bb21460a7c2284455887a171c14d804b02de1b74c05845508724c2c859445591aa220429a4451887a181c84280431c2a21243f193bb21460f1485990b108a211ac8534451a10a385442487e308a24d6c7e644519c2a012c02188490fc64eec85181890302387c0228a3a8873588435790a10e360cac85244038062049c3d9879512ca020a1f3c0a50722017480d82eb0ba2100c1f390eb12420ca493a44038722017480d82eb0ba2100c85a892106524a02201d01b0d220bac26990b1065a0ca49ad896b160e26a21f3c4f71c2d0e4622f91f086a717345448eb68027487427b844d0026005448b40e38ba221d443687e3119a11e412840a58c8a029412380e32c3a47ec247849701c6415c05285d1048e0e447eb846b08be420479a9061006a0174490903907ce1f7c45e8329205a1a4c19990490e3634946b7852906a50f9e2e882508723091c235845f1e6a41840b9805d06a71b041a940e3a3f6123c07191e485bf00fc5159631102a1f8214cc50b08a1038e908846b23f6029414c839108be0b7c46387dd116a1f7c45e84ed0ba23bfc028862b096a1c6c69286570b361a3c346835d118e1f7c45e84ed0d5e1b6c370882d0fc21e649ec87d90f0600fc1238001025606dc06780a707ce038c6ef8ddb087235321f3cef11dda4684998866f2c51038e1a9807d08ae11542528ef701c6100c1f344b589da231c3f093d901a65b140db8f9d02e604aa16fc0a505320b7c17496c5147e466a23cc6533009114627685d1020a1a4454484b5118e21b432988cd15190e4614c8eff21610d3602884fb089a1694b6d8984853347ec2499208814b47ec2478493014a4b048a7942d08d613347df829925d64f4c19b832b0662) (ReplayFast.packedGroup 6 0x32203ac057004203ac001833100ea033c3c984692551033e19880eb00ea4a3c02b8021139e000a03ac057000605cc0868469054e01d40db80210006015c019810306620cd40e084631016591c1a284690066040c11e80cf025d07063d890d3025904be2cf903e819f013c06795b9012e02a4c59830920121e02093c05702e6000a090c05700421e4c001410d821a0326a1684cd0b9a0084001805700660cc40648719023b05cc1b140c988be50b42668793254603240819295261a3accb1c410d8042000c02b89cf0662000c010805702031e4c94640c9b0964a7a03ac0750c5a03242e680210d26000c02b8033020608f41988335021a0a9c2ee846908c6434c9428101025e10bc3d887d70bce1892086c5cd0006015c019802102060cc4086942d08be13342a3812f0e321ec49ec88d52c4221b46f588b1097e612cb1c929e821b0324010800304e60cc419a81272519040636990d3085903262e68003048a015a03ac00300ae01d42e6800300ae00cc0108103066203242a3812f0e321ec49ec886d11aa04046f5810d14f646648cd984b08c2465cb1c9194821b411c824984b08c24114b1c904082030cc481f8a7b23250326276800280eb17341224057804209cc07580030662015c7e38f9f0d2601d40648f6b07665a94408880b10e6211c46689ef1f4e50b4c2584cd1f7658e475d8fad08c23f0a064c33101d609cc02b8f9f00060c9c19a810d096a50b408084cd01923f0a086c1b70386293c79b410180ea0084075827300ae3f1c34983311f3e000cc258a7b1f763cdc750946f1d75032603a833101d609cc02b8f9f000600840818327066a232c79b8039038604bc25a87b1309611844368fbb2c723eb203ac33101d609cc02b8f9f1f8e00840018327066a3f0427981c70e3a12d403a8a7b1e6e04742e384691f8501d619880eb04e63f1c00183270192171c39f8fc280af09cc1988f73004209cc075800306620cd402b810d0d26173438d809500ea040479581c305da04741f484f31eca3e944a3899f05923e82080c71b0b9a50b4c2584cd0e823d1c0fc863d023a30247908f3309264cec79740758006043401086930e36025402b8273066201d40db81c7149e0404a16984b099a18f47b34095808213d404a4101949e3d9425d81210bc23e8203ac10d0e36008413980030662222c03a8a7b1eca12ec1d985ac80eb09cc0758331064e50b453d84cd15a1015e13983270d2e0084001805700ea50b42668101021a173431e86b3119a21b408e81c114f63d820e0c02100ae01d4a1684cd04e63cc4b1c845f1e59047601c81c30a8d04361398f828203015c03a942d099a09cc193869700060084081871b1f7a043418b881110e60402086c71b285a13340018021020609cc1d983dd1eda29ec79c8039025e1ec44368101ac72117c7d7407584e60c9c34b80030042040c075833517ea3d0c03a871b1f520104222811d107e0f74b54407584e60cd47a183270d2e000c010810300ea3ea47de8041088a047441f8843101621b445a83171bce0ecc1ec85371eda37947378fb880eb09cc19a8f43064e1a5c01080030c7a1acc46a884713de3e8c7b28e5f14f63caa02bc273064e1a5c0018335054e1cfc7a180750e36015a03ac0030042040c1398fa90b9e04740e188cb1e71015e2e686b311aa211c4f78fa31cbe4e8c795402184e603ac0018331064e0084153805700ea3e1423491bd1f0e4e8c298407580421cfc03a8327236101d60018327237a015c03a84f500661734c71844480eb0c9c1988003006646f402b85cd048a05ccc1584f5088a21243dc930d01fa46bc2848327237a000c27a80570e36071c0e180950d1601d4814902b099615cca0940759196008202bc0eb064e008402b873f2459015e19391bd0ba6000c13980eb064e3e4c01082a7066209149d185a280430c9c8de827301d6000c2f88021249e3e4c03a922d09ea23e4422887f0dba05cc29a40218c1617c419391bd04e6000c11f80570bc650b46e1845f099a04047c686971f1204146da850b0041040611f942d099a178c02b845f0be2370c19391bd0c161c6c001803308ce04347558ea724661b740b9805d0d5e233446a878327b21e64b1b8e63020204ac03e85110382070c129410d864e46f4086800288cf0434922423f864e46f4305871b0be209cc00183350bd63e44915803309ea08fc816849d05da119a11fd22b1d6246f438d85cd047e013c53d918b05c63114c1e80a9019e06dc264934f248913260f380a90a8a4e2c26481550b6e15ea298c4f50e3614c47928cb108cd17ae19391b1064e46f400185eb0c1517c62f8860b864e0cc48d745f1864e000c0758273237a182c7b78327237a000c2f891b68c17492c9278f91006617340e3824502e648ac273845f0f6648dc3ca8965058517c638e84f30dba05cc357946f09cd01d602b85e31b86171c0198075248d17ae38d985a8bd313b40b9803306c516b641596a4885b05cc57a42c985da18ac04e93c11176647a093c5c709da2dc421640c99f263e7c7b586930a8e1acc3a1932081430b8c1d980a1059101d636e8a64801f1ee43d08127001e01d406445a3a44a070c8174599820a3902298cf2505da3e4a281c5cd0ba64a3a260c2211b9d12fe94a86dd252d12062758e8888cf01842ce8be688a3040c01c81c32c7e)))) (q (q (ReplayFast.packedGroup 6 0xcf2093c4ef2169048614e944c823b0094330410580060b52080c087031503ee5dc80e5818230aa067c61f01f6027a064cd511ad219346b240bd95f62bdc3268ae481771bd463b8d3332363422050c56310c5026e04d837b16b20dd45b9409b942e2e5a03fc5d1303101f61788a9d12f9000e03e8e83001e3a74723807f1c3e175403e8e83081a1024276809b1d2e000c51587e10fbe2a249ec88bd1d26596474081032c4258c498686d302de36fc15583ae8007000c23686468137391c03f8e1f0baa00fc05e8285049e1f7c54488bd1d2637acb2c8e8080ff3a74723819300fe3a5c6f8803b1a4202f203fc469000501f6001836f00fa3a5c04d807f0176028470f40bb800601f474b846d1b7e026c74e836f017a103419790351d021b840bc834716b9028674e86e100fa3a5c04d8123081a102410c800308da083c1b7818b1b7e05c405e840b16ba50ec1a38e8506563a0204dc36f2c4d01fe05e825908da0ab481a88f280fb181c03e8e8100fe387cb2c8e93017a0a242f78e9d0dbe1a4427089ac80ff0dbc05e8259081a10240c9832f055e17dc05d407d817a099c74e4003817a3a2403f80031d0601f415e8df11d02064c70f80a11d3901f674e807d1d1200f40018e8300fe172405e82670e163a044579659065e211c26f844480fb3a2401e80b700fe02f40018e830512391c2fb950b0fb61e1c76040039d12000c74e807d0bee37c4723807f017a1b742a4407d816e01f203fc0cf1d0a01fc05e825908161d8c04d8f511d2e032415e80bd0432102c107840d1cd637c474081930766097c70f800f2cd23a0c0c58dbf068e05c45a940c99d1212449c48e8e8137102c207809b016e064cb1d82bd04be3d1405e840b081a003c73580e51d01026e03f91371d1101fe04d80cf1d1202f4205820f042a10342078e851cd61e34747951b2c9e0b4c1688e9b1be2189c2db80230b9e0bb41918e8101920d1c741807f05da102c20483350e02391c1868c4b07c6328a064c2ed081610342048c95192e0f541eb86ea8137033c064809b02023a5c7428e1f001e3a0c10c820f2cd236fc0c58171168a104c0828b37017a0be4742840b05c21fd45b141058816103c59783d31685040604d82b9019e083c10a825f145e040204dc2b9019e3a242048193020a1c045178e471be21a9c04d87e10f3e54bc0db834a820b033c1978193017a102c2068e851be23a0400782e101cb0ecc74183471929032615c80cf0c8a03940c992f301920cbc7428e9d0d623a02064c0e503261c0474480c91c8d039632282b9019e083c10a80e504be4bc4080c0b700ff07c404f807f1c3d039600780cf1c3e3a1474180e51d02596415e8e931cbe3a72072ce85017a102c20683b3068e3462067c0cf1d2e3a2470f804101ca04046f882bd04be593c740800f1cd63a74b348eb91d06174c27a96492cbe36fa080ce89016e040489b40e5819e387c08e80b701ca3a2420584092cb23a4c6e58e9d020a174c9a88845117a2c04b31980481cb387c74480e51c8e17dc2408df681cb0394744411d9d120af412f80e5801e192a067ce97032637c40678e9b01ca0406744849b09223a547478737141d03960c98e89066e391c38085f72c19033e74483371c8e1c040c980c9934e37c205dd62f0215028627a89aa80fb064c12f407585ce14942948c1880b31dcc87840578dbe0a4c72640218d262b62005c00b0251003e03a873f01d6000c03e91e68007003c02c80030042015c01984f50ba636ba03ec0030042015c02c85cd001e1c6c2f440758006015c02c80210f26003c02c80750e3600843498003012a4794001802100b201d42e6942d099a015c019800f0e36047203ac0590006015c010879301d6483a02cc05900ea1cfc8f4407580b201d48f480030042040c02b8173006650b4266812d001e117c03e8a7b242247d43d987950f62202c3c1932b1cc60b0c8c382e3076618b405080ba80fb117c00180210206015c0b98033285a133409687b1001e08f40758331066a407c03e91f5085e01743c0809d267647fa05dc2c501ca0c4203ec10302e600cca1684cd025a1ec43c1823d0386114420191a3235210bc02e99170f02469405d984b0e82469c0fc871e80eb03ac9094059801e000c02b80330042040c0758335087a0164c0a817328561104096859517ea1ec44058317076646ac465933b0a0101662e7805700060084081817309d650aa007c33123b60cc4001802100ae03244e78121251a118c007847300b20cc4001802100ae01d406480eb0a06033c4e78033020608f419a9285085e017486985470dda05cc38c809b1d864a2c52e9193128e04ba007c3310006008402b80750192273c02c8033020608f419a928708620274007928500ba434c376400f81920cc4001802100ae01d40758503019e273c943810300b200cc11e8fff08620274007885b08fe1a4c31587d50ce2235c0908ec9066a113c86986b32c42522c37687170dae1a0402d85f480b30cc4001802100ae03244e7810100ea01f406180c90662000c0108057139e00cc08182a702e60164986407d866203240018327024e0ed202cd34d0f660d143ca808300fa097402c98b322e504be2cc9288821b0a2c4f940cf8192015c075800306620c9c19a81731ff103260018057004203ac198846901921e4c95440c988d2) (q (ReplayFast.packedGroup 6 0xfbc191833d0b52270c959986f089a316c63b40ef81de3ab411489b3001e0cac09f81910aae648ca169453038e4accc058c7681df530c11493cd1366003c0c8818f324603bc57494532cd2085c05b8305015e08521d4c1612dc64e5a09fc581027e24940c841fd83fa2d241f383a906de103c677837319ce1b1420995f11a15104e20986071a0e2b142078cef191e29dc4ab441387ce12cc1d4440f8752100e1b784288753100c67783e704660ea42d98d0a8753100c67783a919f910361f5896e87532b1406f823303fa2d241f38cf31a0e1dac32695d311920ea43d58a1b186507f66478d0707ce2b143bd823119e633f406f866d081a342cac2966717ae2324be481fd1a0910363368ac501be1944a6189fd17ae3414ac18745014107e6237862303f1102e2ff80ae88134be423843e9827a648a1f3cd0907ce33bc204838106fe0dd45a483e9186510261f38cef0807341c5628cf3049e33f21f4d63319cd0f9e683978316922b14684842919fa288c1cd8c3281cf1044c1983df01cd0f663b594e485cf0b8c17343d39e7a42cc9cc88fe86930d2487490b487875b3c3d68ace876b027c110821f15710dee733803508ed0d2e6338c75189e5dc455541f7966e330c0fb8aba8007000c43c43418006132219ec00314c502b600180ac8157000c05543278006226a18fc003188504660018118862f000c52541e38006078a188c00320410c36001863a8613000c35c42fb80060f0a17cc003123d0bc6001873481ab000c06a42e780062d2a171c00325f501ae001806a85c3000c41441a58006069216ac003244d0b4e001869a85a3000cbc642cb80065e9a164c0030d310b160018820857b000cb44411b8006046a153c00312b10a260019442850b000c3b2421b8006086a139d59f0972154a12fc00303ae43840f0806a84bb494c89189a524ad094e18781230251049e2788126847f2fa411f424f844e19b406f8b11063503be09e80ee847f027c6568cd084334764807849d23a1085637892b3190a318c62b8c89186a136c55941b1836249044f141f980061d6a0f8cb6f00f631320f3d7c51aa9077e1c097ae8387087c1108adc8383000c0558bf0825f000c1148a38825b149c585401982be0062071d7951ab102ce1d18e7480d31ce43838512805302cc8fd80a5241e00a48f29807091a000c90480af00d209fc06981e703be0f144f181b1322a28f45048240805302cc052920f08d6278c001846b005102ce88780b323ca04b4907846b01c604bc707849f15ae406a097c45f23e2004c90182992421038e88780b323ca11ac7bf8035025a483c22f91f1216227a409792090026243c90183e709a646e40719638825f02cc8f28055025a483c24f96f1203504b600180b323ca11ac09740b384fe04b490781c100961a8c80d9211093648240e180b32161070e00180ad1cf502ce025816f221e010c27a81c3016629a4c3c41c38c6e6504b4585370b32480a0e0c003025a483c097c02913c504b6483827f093a126480d92090152243c24390b10a8a480c0968de11efd04b6054804b2b4205bc0db88e4815f000c13f812d015e61bc0fc8219241e04bc235925b093a1264821894b10f220140e1412f83e207e410c80af221e5fd40e0812f24b613ac6fb41c3815e09fc096804b038207e488781f102de6144bff87ef036e070cad0904283f307c40e080af04fe04b4025986f02de083c8218215025e496c60880eb0072111442188b5108a21fc0fc93090cea127432c823d8c1e14d210ac1c1015e04b4275846b24b5083e001812d008a09fc057855530dd07e68ac828521ed07c600180af025a07c4022827f30de222406841f1800602bc13f812d009661bc0e081f909da22240b790430072083c88781f1042a0c94c2881c30f3a16fa10ad1b9148a3b0a0f8c0af041e443c821827f025a012c0e081f909da05bc0f8920f047a0852107c1c1015e410c01c827f025a012c0fc84ed02de1b742e3821903e219d411e820f21fe58840819644847b02bcc37812d0b06410c0e0827f009606244f383250d42614447b866513f5086605780eb30dd0856c1c91b8841f0a14175848883f302bc88984b7242107c60e080af208600e413f812d009605bc58481f903e24844901961d11d107c6142916f03e2459a0fcd10f2226442c0f8c6dd24310706096827f015e61bc4f390fb216102be00780ae820b070485840bba022070c8e840af800609fc096804b08d608c421480bb0092005c044917512c240c41828bf12822029c05782cb0156019c0f893531266044417d40bb84fe4f4c13f812d020a0cbc025800f03e2108417d804901ae16a437892b301761b2c114815b13a902ee001827f001e04b4024941101ae07c4082832f03f22984c0592b30de2012c21085a9063e0c6477080bb0a0e14142658161146107e6c0592b30de209fc096804b08420bec07786cb07620c640fc82b9041e3d047ec81c105123f24589420f8216324465a8ac12b4a33820fcd2f302161faa082c27f025a012c00781f108420bec02480d70b4e50440e3825502fa060c09e86f12566041436592f3186e46020f8c3370656071e13f812d009605bc49b8c40838310e485a4193800628ea0c5c229132104be235812da8f204bc0968293050e45aa097d4791eb63dfc144812d801e6122094c341001e) (ReplayFast.packedGroup 6 0x3c042468447087221243f189c088970134b78421186820cf41538037085e104c026811d1e260844b788efa88733a7c2e98447108a224c08e858707f615bc762871d06663b42209c341067a0a9c01b8e9f0872104a220c11d1d3e39741fd8e648827047474f8e3707f638fa19ec2171bfa3a7c08e8edd06823b5c38c8587067a05942b8433d9d3e047476e83411dae0efc76a82171bfa0a9c44b87e3067a095448681e908950cf674f811d1dba0d0476b87190b16161c2838d970e9e3672153c341042e047474f82a71bfa3b7476b8dc9067a0efc3518ed4877f124c447433d854e0d0422042a79d3e13a422980170682047419e8f131bb20efc71b82551cba010c1088efb015224340eb81e1026e0a9a1dfc3411d3e01042328eeb077e11bc787433d823a3a7c19e804107f6378c2338e9f0082104a19ec453023a3a7c2288e3f1bc609547328043067a119e2378f1488a33a7c2e9849908a1118671d82551cc1114e74f85d30682085c08e8e131c1a12642778451b1b2224c422843e8897639c7274441b1f23a7a1fdc5d307f510be74f85d3042e04747098e0d07f712641fd98d886833a2c1a0842f0882112c2288dd1121e36dc74f8041292e36ec6ea44519d3e00dc21c949708a238c46dd8e3488a3243c77c444b9d3e13a408e8dc1006e10e4108949731d1110674f834102de370427485891e0a59ba1a0c42f1dfe0d0474f84e908ca38b4c69846f1c750d0674f84e9085e005c022811d02460104a4b833d08de3c5478382111dfa0d04a5c442f842e3a7c6fe842f1bd2010427a833d1c2210e42378db2887313d42c498e32cdd084610888572e2d10be10b842f1bda085c021811d1c263a7c21c8db32cde21243f19375138237ec1998df88873085c74f804309d20cf42378e10885f085c2178e0b042e10e419b8dfa88733a7c26e98dd10da233410b811d1c2617345b3442f842e13e419b8439085e381a21cc54531be0ef42c682c8885f3a7c10b811d1c2637ec38d8587091e10b46c085b51b0d103e2c58589081e214421c842f1de110e62c486dd2ce214acc6b8ee6881f1624438887f31ba14ac36e8f06842f085c08e8e9f081e3b7422f846908d63bd478a8de32ce2171c36e87831152393413f829127a63992207c2171d3e162c2c4843908823a2c234846b1de2377c02e845310a2213c438887f10b211fc77e844b081e133426984e532063c1c90e8f0e881f11a4c6e8f070026103c24f8f0e8897162471d990531a1110622f84631db510e610b843908be3a2a21cce9f042e1b74303858b0b1210e476984410a5621ec425886d08fe63747718ee70026103c24f8eea88833a7c26684ed09a613947168ee71dd6045c009949130963b8c2d48e53092e504c17598a3198510e636e85cd0b161624b3885ed10aa214442787830fc621fc42c88a90a5614cc23f8615099a13b426984e502de09fc21c846b1c523b5c0f1c1e3284510e613f860708e24f4c9ad8e571cba004c72d43cd85d64dba10bce9f007a104c74f84e9079a085c01e811d1d3e5a3441f8783081e127478a8ef508de08546f1440f8b16161c2c48d771af212e46ba43cd842e3a7c2e9847d007a04742c5858708c610b4b46840f108a3c5477e8893093a63641e68f0e885b13a474f440f9d3e00f419e43cd8a8a35e210bce9f007a525c08e8f0b042e20fc3c183cd1dce118c2098f06879b59c410a8f0708de375208ec34f1be60f3431b811c879b3a7c1e6840f0ba611f4748441389d20cf21e6c34f1d3e117c234842d079a104a216c46908be177c2c585870b1210b47008ef1013a1b7421c852b10f621f442588cf31da120c73b859d2c021c5458f4439899a13b49fa8e2c885b11ac2c58589085a59c4217c45300ba377a216c851109e21fc42c98ed1d32177c2c486dd0a56133427693f51cfe3872209c5891dfa3b8c36e967110a221fc29584cd09da4fd4718440f8b161624012840f08de118c6e48ed300ba114c42788591cfe4e2473998ed1da9103e1a78dfd1d3e162c76d86dd2e660f143788ccb181a031c6bd433d8b120cf21f3c6df07a7174cb4693c51082166c45543bfad1a4db4b38433d8d6a5a32191c8950ae10c163bd890485af530c06942178b9e38ca10ac58b0b12631a108c48f08f5083e25288f483eb11bc05741c78e3213944b441a388d22b9a0c7d125093a44b20c5c4d5214906066b48da7049e367209fc31b2f0e12aa097c501092e127426992b481df089cc4640bd827a08a44d980ef2986198c0b7813f074202f40c581a3025e16040ae893303024be42d285db020a09ec107818e831702f409f83a1045226cc07794c30cc605bc1f7818b0422085c0ae8181038e112c49f84692d6a0904a3c818f07a5071e0ae8217038e5b6c12085a50b5e635416b41c78302198c0b783d3031e11a4a3c418f91fe44449098f81141613b416f418b817a11acc8840bd827e0e8411489b301de530c33181b717f2602c0c5812f20d202f20c5c66302de05740c0938d07a625cc8f3819511fd04be11499110112023c0c9818a817b04fc1d0839d30160dbc11489b301de530c33181b7002e0f441928adf019202f4113841510721eac0c7991100e60224047812f01b203e20c7d80b02de05740c0938d077d04fe0fa8229136603bc09f8191031e27e4c91815b06860cfc044808f042e))) (q (ReplayFast.packedGroup 6 0x3b3415d84cd05b207ecac782c885b30b643da44dd804a10a433187770cc218dc4ee84db0b220824b94942f095e00bc95983d1066e39b45c78b3d17122a545bd89bd1739136e399866289ab291cb5041c588da02fa005c79f27b2071424f800a89972cb4af18b2885df030417793e10ff51326b1887e10012244a1bdc29106f512fe6cf8d9c8977012c1c780be88f315b4478952484b7096c47a874d06a10b3e13f8ec700960e7c05f41af847e06bc38685c1059e54aa23bc22704462cd2229d23b165a0e0462c440d88d611da18dccc319f23654a51939b12ad04b62298baf025a0c6c600840d0da6301493b85270a462c2c5ff8399153e302423c8bf31dee2ff2229c40d08a62c2c18d8c010a4612fa229c40d063612ea096c40d063630040968c0509ba10341c084db16150c6e18d845316160584264839d28d1114e2068bfd0636301454f8a23175e027c49c84cb18110c6e5f9831b150610343b88b0b0702107441b88c5107221a454f8bfd01be14244b88975180a138433695d329ae3bdc25580ef0c561824306844f2c6e0274ac7884f109a2f8c42c889d0dfa114a265c4d5099512febc28bfe881b301c25f8b0b180a10345f984df06fa2a7c03d84e1953e30143b9893517f9137e60384df07462eba26fcc07104a2eba206c233081a16cc60444bf980a12fc26ecbf308f2502460444bf97fa12fc6008c050ee62a7c1138307175e19b4c538be306e25f8c3938935106a0a2cb6a44db86fe0dd45d7963317c513566028bfd0c9e136c5f9831b09aa2c2a26dcbfd0cda1dac20696f3180e2a7c60195d315e61be4462844f00ae563c5f144d58cda193c11283e1306d132e2948bfe88f31dfc5fe866d285e15644fb922317d60f4437d8479013d12ee2938c00881b027c3b5864f0996103447588c50975132e1e8896e881b193c3b5959b0ab258242068bea8977574c5fe431b97e612ec18d8bf28993022404984c908ca40da264c09303ea2eba25dc4bf180d11262248a3486370c6cb4b84bb06fe024c5d744bb86365a5c0398a9f09762ff218dca9f180a0dbc18d8837118a2ff490a83a1175d12fe042844f0d862a7c602823117fa12ac1d4886b06de2de225dc22701be24d49de89450e8e1e8c60388612a8a021225cc0c301be03ba25bd1e72652477a1c9d669017d08be117815f07250b7e2e3829105bd12d636e803f14562dac3ef859b117a3aea120c241015d0c461888d8c8967209c66b42d585aa5f9a038c01b00e1129641d840e859313fc1648b7689371dc4077449185a604a20e0c183038112369a5867e891305cc9ed4483806a5fe2240cebf11f511fe27495c288fb08c4504436194521ed21acc35906c20ab223dc495093e3eda23bc46916b5119eb069110857f0bdc15f896288c305fc0be80be88ab421485982e921490ece1d98ca680af015c340445380ae2932228c0572a8d112e02b9950882f015c20b444180ae552221cc057114110be02b87d0885b015c3c7441380ae1f32207c057114d0ffe02b889e87f70fec784910487f7010c01f90a687a7429c855848f21650efea16892e869b075c0d38a6686830b8c13d433d8c4612ba191c6dd07a50a9e2f69164800314b444187b90f3600042fe400380065ac210bc6170ea6085a139c51920f2146a10bc75104e50856062809e83e715dc0d4822d03e508462e48444823b04242c6828480af3a7c10b821100ae04746f48215285a11a42358ded1c2236cc73387e1110213b47514215842e015c08e8de904223a7c266845f1c02634c1fd8e1108da36ca08ec057042e0474705821108d2084474f845f08d60cf208ec21109f6085c02b82151bda04742358db2842b50b4108411d842e015c10884691c220a4410b8057042211a47088e9f023a384c2e6845f0dba3804726932d0429015e1088e9f08d2015c15384cd08d650b422f98f1320a1b742768e1908aa38b2153c057042211a474f82a708d650b422f83410646377cc698dcc868338ecc698e2c86470fec0b98ef11ca60d34c798e66854f08441a084f707fe0a9c108845f1d3e3a8c43e88cf11061f8c73386dd10fe22b4c69811d1dd63bd47299523001e2c9475e42a79d3e08441a084f707fe634c36e82a7023a3a7c2c38dcd1dd63bd438c83bf1dc652e435781b7064623521ffc057042211a471d845f1de20fec2358dde87f716240b983ff04290d061a08073042211a474f845f081d0d06108834108d637521a0c2111d3e637443688cd08d60d021a6c5890dba14ba1a0ce9f0d22015c10884691bbe3aec6db4057842211a423580571d3e0a9c19ec4ad09a6103a153c45f0421015e108846b08d2015c3c1845f054e63dc6ef42a78422015c3c1833d08be0954234811d1d3e085477a8ef10b1259c472986dd054e1f84440852b0a6613940b797f31dd50cf6108846b08d216246ea8f072c6e117c77340578422095423584690fb2015c6ea98f51e0d015e454887b0fb20844235846900a2047474f84fb089a117c2e1833d00ae0a9c78a8ef50dba0a4472640578422014427d844d0b86117c12a812308d23a7c2308e530dba015c0868e4d1c96390c13f834c867b16246ef8dcd0dba634c29984e502de5fcc6ec42a7a6ee214c7338ece84233a7c1a0821131f210b4108c2a70682047474f833d0ba600dc217841304aa110410883fb0896) (q (ReplayFast.packedGroup 6 0x2abc10b8aac82db1934af6802b0ed208ec0a4822d01c204c4127816d01b2084c0eb80b7127d05b6af6802b18d20894a5a874b029208b405e84cd036e085c0d481f331fa086c05b83d10e5a1c8c00e86630a8601dc35290b302da47341a28357291646ea098c0bd150a2c9c265861b16362ca411381f3083a1bec05b8831296a04c4b0988230cd21a2458b423babda00ac05e823b0cfa19340a4866305c20e041c580df16410b8611680bd18a62c740d481f305c22a021c5c0bd0702550c58a4235836a2ad405e95ed0056565c62c8453190e06f61278c6e836b0e2c0de8559036a2ef42b08235176d06d60de85590ada2ad410f80c3078a53acacd8c5909aa090425981b50b7a03da1e2c55900562ad4acd8c5909aa1dc423e94f0871706f42678bb30ada31e211ad59b15322eb411a8aff07160f141b9824117510f1654c8bb9049e2ec21c5c537078a0e2a11acbad044e53ac1188bb9028626cc5918235176112ce55a847d81be31ba1e2c527005506f61e285630ad21564a1a834b164e31cc10e978f022a32046298c7b155e10040a88c690186037cbb881bd08810d2e3bb959b004a16d41e885791556030c1a543c5878a2ecc2ad8bb7004a1d3a1e2c3c500560e6457f978f17722eb454c8bb1083f0e0412743c592b6248c29c438b976a085c5db4383a7be405423e425fae125352120c6c5071e57ba0fbcfcd203e13d480841e984fe09020ebc20901dd06062b6970b07c6555a09bcb5f0aa5007e0fb838b03d607842c887550ea21d4c0fb81370542075c171829f04aa07a400f813d009a052487096f1034a5a0ca6c968504fa16c4b98413783d207ac09b846b078a097ca61836f0292209c4d7818084bf0e6c0fb4137809a09540fb81e903d60784a6182b10cc611a41948149026e16443aa92fd133658ec97889af096507de26c81e9014e095412f838303ee107c97841f787060784165825f267a095405481d7027a0b840f5813d03ee00ac58a85290292309a0fbc41f08d204f40fb9139135e0ebe6f78194870707acaf5425f83d657ac0f5813d2b3605241d7838303d2007c0f0958f02d60b2c12f41819b0e060457d4383809a03444c28a6b06b60e2c05783828aa73ccc49e8fc08a8f008c89943098b6e17e4184454585da27ea11cc693047114ee8f290a723d2458c4d591b08a7315fc012989c8a6700dc0218f4e8a6302f4069452f8e82209c1f98cc4897b209c662420586fa0812080c15d020108e611c853885bb12f416e42098ee60822038c01100e1120e02184828727003c1c941218bba04820efc22503bd14563b9851487574edc31742e589d2275a142c3ab0509044e1728112840b089410244a98ac612a21dcc7750771146ebda900c818f085456080c7154514666cd8cc28057318c6168c850056322455980c50a362eec05e8b2b0446146228dc02b1566321461680c51912087c28cc71118d900ae015823313fa318c6428ab3298630b43288bbb190631b4050c66d01be02843a291d28057318c62b85191912146c5598c570a323214644864d005631b228dc3e118591466a618bbb18ae14641ef8c2c8a33315ca618c85156643e4bb88c6c8a231464096851117162e1c5478b7f0cda037cac28b368a33146428984f70a3614bc28c8b6f170e14ec547451b8a362e1a297c51117162e1c3278b368a3719b45bf44f786de13da28cc51117161dfc9c18b810a321aa41158b888a332dfc2888b37170e2e2c3b5864f2ba62304469877f27062e042ae893b1709144e289891d16dd144e5c385111716197c59b4511966e1de45b78b87298604b4b4c8837118a1dcc5bf8a8f0cda037cb3389c71716530c096450380f624d218dc46904e711ac28892b304e60644281427388d6144ca1684fd2b3611ac289942d09fa13ec22f8511004a02fc15a851904b24acc6ac82731af62bb428d81fb04d20cdc314831a8a3747348e591c7239e274c8e1451988d61cf4289c51125660adc4f18c628a2311a437845039cda2e2227fccc3197a148c65d43d98c9a0f6216dc6e105b511262e4844889ef1f1486441858eb20cb41b4417f82fe061410d40ad815a435a16ec2dd1fce00e484440958d260252144c01b00222264b6b828889e311ac7b844e18ee21dbc65944df8eda643c50644dd801a404a26dc4991f010e1e00788f68197190c065434789b659ba16fc17309da0b7a143c2a513cd001e14381790dc20d1c1c3881d103e202c3cc80070a9502d605a983289b721243cd8a5888b3084436e93fc88931684ab38210842b030c10a44278d064f9c60743cb8336030422042d99b46066c36342d580863cea15ec041007e3d4a08ac2bd2d2a082c22c80170afe1ddc0128629066e28d4a2381152e3d0af6b4a820b08b2005c2bf8777004a1124b9a42178ae6085a106d71b192108263b8876d1b59069616597bd14d5039e05292e8816b039c8614091857a0694238402f89b603ac1a786f0804b03ac01786f1002e5ccc331877701a6137426d8591285e0824106804b004a25e423580910116198495989af0c6e02d4766802d2232361215dc09327bd00be1e582d50cc64e24a6180d309be11a4231846f084e02fc13f86231d9a0b6415d802f066e1afa26fc3cb05aa136c373834f88de277216cc7530ebe17642148e7f09b6198c9c4942f0b2208241a784692e52) (ReplayFast.packedGroup 6 0x31ac63080df02b603646439543185503664fe86f1098a11a40874071846201c436183a5075101c6036823102c204c400b802b01b20dbc61e89f92b1e5afc367992b269601c40a08a050235036606c8ab100da31540b68c87026231d42b583e32e1620e43e480e503a50366558821f00da31540b68c87026231d42b586a9045e32041f1876d0462058409189f9031a0dbc03989810df631240d982c501b257a4615422f87c61db437c83bb1302048c1b789f882db08c40988c75156227f46308c81018631ac06f84a909d61282098c25f156231841798b29044608bcacd8c5502da2ee4a6195ed190e19f409889a3185505b611782f32b3631542008ab11652088c63084cd02da030c1a58115190231f4635819b02a2037c220422f8b0215fc11742f3817a0e64117cbb902db01b462a8ab1043e198c47f822f241501b60db8ab1004e03ec036802b05e65e3c643876918c2034c33188ff02da272c83d857319010bce036802b18ea0bcc1e892231ec50bce63a806d005606dc55880fb043e0bcc64387690ad61aa44ef8c4905ea27dc59442f580da0b6a179cc6102da06dc55880fb046627f4640819b0afa037c635406d846616cc0db8c87004e0f940368ab101f608cc09d96c526d623fc80e406d956203ec036422f8afe15cc6308c8719020f8c117877d092e56d2170cc490df6321c630816d11fe546216dc52900550a2e1b7816f07ee486cb7a425f82da3182117c25f2a49028662e837f1b09026e4f696fb01362b4c37a836f014208bc1f48be4845f1dcc11380c12d320f7cc4589c7107201cc10187c92f8e072a06dd699106e231441987f71072217c3d583df01825dc43b986510a1e4674a8994b3181e1a0c33580db13ea399c9aa84a2814308bc04d80bd17ca08c44f68ad313fa2fec6ae8d630ca20282117c09b017a306c5f2809b15a61bd41b789ed0182648c01296fb045e15b45fd422f8c9e048c4df81d30f8e1f0c3e487f9106623b417982f52d321ca415c82471ace180455382da845702f4289421db28637d4b0390da835b508c05f411b8436046c0d64215a4fe1bc401541d594ae29520e6c6930e362a6a013c02719b2073459d9191043a25740ea81b7157e085406981cd00963c8a10ec21d12ba30aa10ec1cd06ae2cea0eac09f043a33840ea95ed19a507560e68b3b004e075210ec02719b20d440e6c1cd017a027a0e6c1cd036e33046c78abf045608bc10e8abf198207340db8d8f045608bc10a8cc901be15f40cc89f7195108be67181b71966346c8fe9524845706dc55f82151982087c0e68cd3004e33641158cdf1992037c23a80f7294e4c92115c23113f908761e89222839b2afc1cc8ce3039a33843b480bd043a346c659988f1072027c66082218ada272210ecabf017a027c1cc8ce3004e3364b798cc119be050c1178c9f080a05641bb41cd957e02f404f839919c653ac2b98cdf042a1df47638cb2810b11b43784027843a2cec55f80bd013e009c6698399042e338c66f8085196608543be4085804e334c10e8b3b046205840a191b326ca08bc9c0846f015e30aa013c21d16760214acd85590efe2afc05e809f043e50241ce89f72446338c4fc8ca907a2487c09186fb004e338447789e0810b087459d81cd19c202141d29898839b32cc27081cd043a2cec05e809f19c6549441c87c91062208c110822b06de0dd41c5422b843a2cec1188cb309c2073405e809f19c6549441c87c91062208c41988d304422afc10f856b1a361aa426f8cdf03660b143928713106a236c0b084570c0e51541158093185602bc1818d22845705848da86332d2d073610e8b3b017a027c1188abf02c227f4a1a8cdf198208542ac819b2fde32a414584c110721f243d581cd01ea048ca3d421d843a0b8411582e1043a1dfc9c1976f19a50b8610e8cb3044a0b84af68ce10702373c41c882f10d2530c671821719be1be49c1875319922afc660847501be158429e84a7095a16aa170ccb319a65dbc10e94c319c6334c17083d719524e543b682250d861dec91a8cc12f8a327c66f973106e6113c20e883910d2332455f84752cd50b8610e94c319c61db4112841b106a20cc3de88d305c214a4670877b2f8a337c506830506de0e3c1d18c9f1856053c1ab84ed02f50d5e03d8abe85c30874a6182e119c5087604f821d06ae338c1e28cb31a36549441c87c907b2334c55f856b013e0854ba243d987b2549441c882f0efa159476c94d5092e33021ecc21719bd0f16214835719c6027c1c4839f193e3384202814f0a52334c10b8cdf19822afc1bbc3f919910d5e04f835706ed0e2eb9f8c9e86af0c14c5183a317de0d5c09284cd18562afc03d94a113fe3cf21bbd76f06af045466943518a4e2cea170c5671981094e1cb84068443027c671856b1966088465483fd004e094caf2428b86de5cfc64f83751c7a338210ac2150182330211dc29305160d4211acba116ea2cf20dece030379075eadf8518837b334c0dace0319ae193465d41a9843e030c1ec416d836a530c0da85592e0205b42b38ab5045a02f4643813b18b200ac22981bc82db5c040da816d017a15646278aab2bd60ddc63a824f18cd05b62ac959b046a15840da8559017a57b4015813118a62c7410b8c50826357b405e81311902085cb774131abda00ac3b4823b029208b4070813102da))))) (q (q (q (ReplayFast.packedGroup 6 0x5c0b34169802e05a2016c01700590eee00b85c0875b05cc28843a98a5202821cad1c1220a0a347ba42f385e602821c5c65101410df653e849f1a4d099e9598267214647048d696ad239d099ec05853b06fa010413390b486fb02bc1be90b122d6484450e91b886fb11241f3916e82374acc378811a86f31a84c6f42c185823cda133d08d2162099c85043778ca25b221bac04d10350dce0bc875c86e3175c12241c1808e070216cc2d906850d5e294851080bf017c46c43518186554a1a5c5ed0bde45da1a4ce6d16790cee2748534810b0e9419d808503210cee02a86f108da20044934339874a1bc4236967b03210c5e18b80d286074a0c934848f24e10bd67be84db1ee90bce288812502590b8600791cc85b7174c90942d9867e48f475483c085833fcc148907e857b4444909920f096a42ca142c77309c232d2084c1090162121c1de81550436006c011828485170294b86412f936204bc96442638692028212fcf8102e642ca11dc2b70055068e13181a2800305cc0004233898e0cea117c00f279d08a6241825083a701ec61141d183de07ac19c418f831e3f8a099c66f0265072e0b990a2836b5bc40384199a2f205cc6b04181857a422209dcb7316ca0f5458640f1ab460282077c7d3277901e6077806d0276304c57b82331b4a0a2c6d3876904521aec1bc80f11b4205640cc8d6503960f8ca92883510720b6440b88db0f92561c66980c103025fbc0e9807904763b0c372419981e236841198da50332149c5ca40f183a22e541198da50516369c3b4813b18262bdc11881991aca0b641f1952510721f240da82c103a6080c09180f100e657ea0ccc13b18262bdc4fb92232b36351401383d10ab20664060822e83a304ec6098af7036a04ec609828b1b4e009c1f280ef00da072c6b282290466369457b821f2b361564a36938f0f4a20643e1968732ae07441878d45032e16141f59908845303bc0368d3104522e540e58d65071210a2114cd310516369c57b813b182608a466980c104be04ec60989091a8a06641458da707ba08ba114cd31071a08cc6d2828b1b4e1da409d8c1315ee35941f1952510721f2416c82290582074c101812301e201cc57042d98276097c609428b84660a2ca048d651b4a03bc036837f0ee204ec6098af7014212e46cc428b81de01b45ca81cb1aca0fdc077806d03964f346b2423384660e94378846f02c108ce077806d172a072cbc48d6481df25741198b950276304c01380ef07ca369457b80c12e2635941c08181051611e4050418195ee35944ab88390f5604ec609821f1632080c0c0428b846605cc5ca4233846653e46b2423381de04ec609823304bf15b4050423381de2bdc0138957107204ec60983e501824e3a077cda5004e369c07794091aca1dc4119943481df369c49c80ef1ac908ce09d8c1315ee15642ba82d88303060405041df875a38f209dc13b017a2e5209dd7811aca530c6d3822d15ee088c050802703be0f84701813b2b6a15dc6d141dfaf0235940b780ef9b4a2e541c08af71b4a366406f877103be03ba117caf70afa037c6cc41cb8396304c57b807b06fa089ca618da70eda107441c87ab045203d20e5c0a115ee030c0e5422995ee077e01380c50141072e1be8af7044e072c3338837082a0f7c66941cb95ee01ec07a4181818606020dac0c3014106cec2f86d482db17bcab4410185224422046c13d045204044da808d132102860e58cbb014205b449c90fd1aa2360c57280cf2ee235d20b6c16d1aa208cc3bf975f014105b60e5812d1b0606d40d9816d3099072e6c18cbb0142072c6a8822b298608946c381b507c205b4c1b41cb923a02820d9c1b3080635420d9cae51b0610441b78cbb0142072c09681b30a220dcc1c08d29080e36120d9c36f0142024c2ab813d045206ca0e5c773044e0dbc050988b2d3203044e383df1072080c3e481cb024605c4c91851083670e545fd40a198ba02840d9822f1d8e354457298a71a520dc40ef422f8366028462e85112f123544572837d03bf1c3c6c141b398ba06cc288807b15c906ce03980a102c30e944ee40a1a4a2360c62e80a10a2205840d98d5082c319e4050c1610142506c6a841618efe05820d9c90102db19b46ba41619aa202860508ae51b06494477b8d74826301c49c983f2823702bc01540fb8f7213ac09540d98ba205cc26497f680e314fc26b84b680db01c4594813118ea0b6c0368071097501b6036807101b20dbc9e796f481b303ec015802700da036438a80711652046cb53804b1ee646fc0b9800f004a429497888f7003e55ca08dc06d12dd03ee0388b29026214a463a406d81f60fd403640fb804e0f4406c8715156201c45948223026231d462a895710721f2407d8bb907de0b8207dc56b01825d1206ccab100e22ca4111813118ea321ca618bb9024a036462a811b07a20fc462480fb0332072c3e1883303be1054145802a8237046c0388b29026231d40b083050a4a31f20b0cc870236530c5dc813118ea221c640855f06de0584384802514a1058606c8c5500e22ca40988c75190e530c5dc81251562088c624980112aa514208dc071165204c416d8c7481b3321ca61806d80da2ee2038c071017a2ee2038c13118ea01c463e80d90a4600aa06cc0d906de039652486f081b301b462a823100e22ac40988c75074a) (ReplayFast.packedGroup 6 0x2cc6ad8a0114de5614228812d0df2079a059cadd29861d3c09683cb1aa90266af685250141015e02b8add2b1e353c22780b31ab2026428896331aae313452f84aa8133026405080b3032d026602b934b095a02640968add042e04546aa82571ab6066cba4888d0f960bba059c24100ad026602b816b15ba02f4288822301321decaf6958f1ce25f1422797a332520e5c0d28d4f2af6355a04cc0bd0a2235641d480570b024624ba340579422285456e8d1f01c2055c67680dd00ae06dc05e94c30456356c111814f1a9e355c5008673017235640fd86bb041e09840718217029235543d188bf0df203dc07c9667082e0264018819d0f11015e6ab8057022a02840968057038603840598d5903420d5a02bc12d01c202cc02b40b98d865dac070405781c235640ef8d1f0d7628046ad815719da19bc070827f080a1be402b840f0cce02e46a741579a3e084c3bd8d590eee356c3b380e10302355c17b85091a9e055c0efcd55042e028429481de82af19b435d827f080a2b7437c80570872103c4338817017212ac09687e72b9e08aa05ccadd01be10145088a150386066c9de80f70826112c01880b902ae0d42109c18115ba084c09681c31a9e037c1a680f684270384115938301c602ce31180b2832f14a46ac41818f5623246ab81812986356c6a7866d2cce32ba0c0c0e1030235540cb81dfaed214420cbc12d0386355c3d188611a3e101456e814f1a9e037ca5e866d085a11cc0cb97291ab6067eac28cae830304b40c080a10f4a1f0c56e855f0336067c288834d2fb5067e0c080a1025a070c3d1888501c2067c0ef8d590343355c1988d4e833f08c429b812d1ab61614ba48591095a43420c0c7a50f861e8c56e82171aaa0524096819b030214441cc8d5b04ae0bba0c0c2171aaa066c0e187a31a3e101456e814f085a037c6a74149842e35546ab8d1f080a57b4a618d591ab6280435d86f907fe19b46a740e19a3e2b746268181042e067c28881a5160a088c0a78361029203840d08ced07561e9c3d288170f86084c6ad8d5506b62b72109d5ed270624fc6ac8755042662f4ae643ab833e144456e81a504b7088c9de8d4e8343037407c87a70f46205c3ff825a81c3060410b819f034a2b742888223016e0eac3d18d1f160a0d840a4814f1aaa10146a780df085a066c0d0812d1a7608b42c080e0875703d456e4149829e05221b0c1150301052656e8223024605ec3dd87c3042e35546ad814906b704b412b819b05df1c84657419f83020bbc6ac8c4d028646cc039819e85df53acc6486c309f2250423791b283033134177835b074a3134177835b01d60dbc68f84051ab21aec0cf8d570302353c039860f242a19b48d988c3117e0ffc19988db0dee115c61d918e86b75a5c039846f1cea067c6ac42ef814214446a785291ab22b741118b0505de181cc51419f817a04b40e18add1aae26e46a7419d833a067c69d8d550e2659ca1a8c15308750d360608cae86630cc462683a101265a5c0b08d5286632b7490a89b9119201cc4348161046212ac0128d53089e46cc9cb954b066638aa0b0cadd1a9e037c05e812d046227f46aa819b1aae070c0b083a507420e346ac8c4d1a3e48542028159118a10ba0b0cd4f1aae02f409681c315ba0584039846f01261bc462689b91ab105860b085231ab106066ab8a010ede35640fc94eb0e5e0e94973818085df2b7406f8d57189a05bc5118a1b05de35643d28a0103f21f0c1e894c3004a04b4171874f0ab215fc6aa94cd01410bbe28882ef15ba0694c4d8d5685df2464575850300d90b8e01283d531390b5603c94cb10721eac06780f4857b3c6c43284f51b610a263ba873907820ee20fcc1f90de259440758e2a843f087c1a8410d8dba04320ecc1d9069907e6012869483e304f41ec41ef81d661c20f4c01507d50796c34836083bb087c177400b8072002a0d7c3d1035d074e127931c834b07c456e418183f21bc2098c0c7025a330c0608aec8147444c80f92131b7200ec4d387d90fc21f6c8f487830f321e1c22f846b23ea26647c1406bb042502a027c08508e100fe28881d31575007616a84830301000600080d303de007c28380eb01a607bc000801f30a6028403880a9007e530c0ee81e50262169c00e80a3081201ac01681bd009e60fc15e40a385120f1200ec1ef03ca007201fc0eb0002034c0f7801f30a6141c0508071001e06dc01f830d026100fe13f832507550006234833108d6034c051827f03de007c48194c301d600040de82bc8003028c06981e500a22904b5a827f03de007c48194c301d657b405e845f034a0c942848b09057a075c002803f0002600a002c0052161028e06994c3003e03ac05188ff0579028e06981dd03ca02bc17180af00a22904b5a819301460d6c0f44407b0161fcc20344038c06421201fc03f221e3d3c87f8793222500fe1258403007e1f843cc8173082a0b0c8f84415807e1f6c3c387e10f321f643c182df133247d2208c46723cd101e7ba916316aa1a12201cf83096a3dfa1f7d1e90932483200bc0172481070600b81c087d7005c2a340cb802e032a056c017015906be00b81ae8033005c00c41b1802e06c21f3c01721c104e600b813887c3005c86b43dd802e26321ecc01714650f5e00b89cc87ab005c49143c5802e26521e0c01713150ef600b897e82cf)) (q (ReplayFast.packedGroup 6 0x20c8f3405dad1a211445e81768013019407f800900ba483c19a95c68013484c032807f0012017490791e7021a473414980ff04aa407401895690b360b92086c065066a03fa03fc06505c2019402e920f01fe095480e80312426171c4a7816a80cb01cc02e84af00ba4444907806524261b7403f953102d501fe07f807f12350196032805d222201ccc1f8e2480ff019402e8073307e03fc03f8411003e12ba03fc0ff00ca017407e827280cb0174039983f01fe019407e82b70429019680e810d24260174888807f006a01ccc1f920f0dba117c8f99531018a019202ec05d08d2043202ec46923ce03fc23191f300ba06048e680fd08d2479c23191f300ba06048e6800f222259b442487e3242603fc0cb901c83030a3488892132cde13a4a3a8180803f007c026825506664cfc97841978b7e0ccc8ec418181fe174c3708177ac420cbc8dd40ff81fe003c888812100c6484c8f380411f0242ccc3c810d02ee40740cc89ef10921ee4c3c895f018263920bbc0ff02ee483c007911100823e04859812123ce484c4f8828322da2fe40b982450b3e06dc8dd95b9131105de859812123ce05dc88880411f0213ac4fa4177801e03fa090c0ff001e0484020911108d2483c7c0837b02d50486020825e81ff01040c890b31f0247340b8812101fe05ae22f91f281ff01040c890b31f0247340b880ff0243043428840ff81fe11a490740ffa16601047c091cd02e200cc14980ff2425010623590b30082479c2758120808311ac0b790b308de479c9079213008213ac108884510fe1b7429a416188de15320acc46f241d04868598041009609fc09091cd22a6444414d82a922da11249074121809609fc21e854115a904368f3800922220434859815906e20484ae24159a22261e4909412182ca0dc2086d21323ce0024888966f09d220fc424884510821e0c43687e310fe1e1c4e091cd01fa407403383f30b7e47640f68121240a1a44086920f08c647cc4b6850b054212c41868176824313e40674009a3ce002412a806707e6020c909966f107e2114420878310fe1e1c0909205128e0cdc27c8379230a476497983c7076646ea090c10d241e003c23191cd23e605e437093f6821b1b74086991722da47cca3285090a55020e2749212801301cc0048083001e0642004d0b302e6479c275803702b21114090884923e61e6c231920f0012020413f80af05264c3c8e6834506aa6172004d1e709d605cc00488a3036e030c069901c810742cc0b991e709d600dc5498159088a0484424884523e61e6c43f8463010608f4907415985b6479a090c44f00e611c40b991e7006e13ac22288490f36211443f800f239a152c8b681210da614d20abc04d1dfe06d202ed1e7006e484c2e9844310921e6c02e855102e62d1c27490b3239a0cd456a4151866606620a4c47f22f503de07b837d24f5047e36480c682034444881871b222503f600f80d281f317bc15340f78ab20df453e849524dd039e41c883110d21ffca7e937d2945038e13f82a50e61038690791e5014a1274a5c901a819b3dc4298804a818f13c48e0409d864e009403380cd01c60c9c0128085013a127cc5b849709fa59eca48942d014a170c06380e10dba03dc22f914081c3117c96640c7814a125c018816f018e03fc8a482eb0499031e08080a4813b038c06680bd064e00940b780c709fa59eca48942d0b8602749078085030e009436e983b01cd0276a16805500624bbc97091570862027411b829108be4b5402e824d0876261c07e8b60818f021401280bd08d20384063912125d9038e07180f908d200941939083010a061c80d86dd001e0b0407340f9866a0c9c071802520b24154066816f228e03e423190630a0213a4b3789a1108a3ff443f82a1067614b436985090a16270c30c907481f30c9c071802520b203340b7828b0a021b74b378f030675038e19380e3004a019a071c46908be029404280cd064e061c07194352c0603e4249906f20ba1b7400684e50e32419c27d8da881f341f482f89d30dba41c46cd84fb285a3fba071c085064e13f4a48942d0b4a038c8328fe90dba03de14880e7874200aa071c4fd285a171411880e31fea4c1c12640e389fa061ca1686dd001a05bc1c683a106f600ac7f6851d023e0d02066c0bd064e061c0128231133e02140718f391e5e3cdc2498f3308be11a427e94911e5a5c742d4800d0dba3cc4a14839d066627f431980cd1ee5038e1188025064e061c4cf8085017a11ec07192131f8259ecb8e80c78dba031a071c187004a11ec193899f00aa125c7d98fb909fa59eca48845f285a5c742d285a91f563d5436e800d0bda00ec175854912523ec47af827f022e186408f895305890386052901b01ce125496f40dd8ee61f3a05cc3c907e6028202bc0571ab602642888add1a9e037c05e812d1aae19b40cf40578132144402b8d5307320584050409980ae05bc05c8a1900ae02646a940b9825a2b746a780df00ae354c0a880b3189a01ec111816f009636f405c8f7101c21e9c3d180dd0f7a10b4791894d000206ec7b940e195ba02cc626807b04b5037611187a70f461ef421681b9129902e6059816f09ed02ce05c80b31ab2015c6a98523014102e605980572f0a2862059c0571aa6094c68f86bd02b21014012877b15ba355c6578d4f060e037c33685110446) (q (ReplayFast.packedGroup 6 0x21c01294c30132034c0c9851081331d3c3bb965b0e82530c16480d3001a0c6c235800f02a1021e2bf94c301a6009400480992b86032427484ed010e45ea04cc0a90aea0094004942d066e0264c05865100f102a62ba80252986034c05b81f911ee4bcc007942d1cde3f644ce806701661444096838107be02a2064c38b00f102de21183f7070d02a6098900e8133028428894c3025a049404380d3004a0cdc15e81f7057203041fb83f10da1021ea6180d3004a50b447b9179066659ec0b54077832205041de40118022006c04383bc80e3075c00440338066530c331800900e201dcadf8d9480e302a4a618663001201c404c407780ee02a6a618663001202f4ade8ba281335e04a618d7115c602646af8223001a4ef43d1886111fa52f46b68577265101dea618663001201c4112838100ee2bf45778af112320034a6185290dba2bec2c083ee80ef530c0198209044a0e0420e88390f5602f449a80f51afa02dc00683f30b0212fa038c0332f0202f4a6181b700e2003401280091b2a015c2888aef1b2608941c0807b226a01dc6be88351062037c09f8919102e1ffc24d860d02263c342938d8b0fce4624ae78d2e80e301cc0199781298601c405e8d9500ae14445778d93044a0e046be813f2c5a2462038d4c30cc601cc064858100e20fcc9cf80a90212051c0684109a986198c00480bd033639b40b840c9a986198c0848009017a530c06481719746194459f40c980125e04a6181710a5203220b8c0092f02530c1c083771ae104260048033298656fa019d781017a08b4a6186d32bda1dec01285912f8a04240ce803302e2067c03980570a222bbc6c98d7d00f63194311825308e2265c227813e82e300342888aef063601ec1d18c64806700cc00683ac806700cc09180730342015c2888aef1b2635f41128b5502e201ec09f9131123106860b981a4833b1decbe280bd045a164408480252bda5e04a61819d036a00340d041b580ae2bbc5008d931afa629449a860706de153c4cb41a1801206940ba81a10192012c2758f74834b2e645cf8b9109d652b20d0c175074614320cec77b2f8a02f4116859102120094bc094c3033a00340cfc06703d60f4a0cec0570a222bbc5008d931afa081449a8c6504a6265a0cdc1f3000263f20c9c00d07e505de3268008826719b40994159815e0ac4611800d08e1029624e902281073e6c8834031806211ac80f917101d64044b56900b001e0c947ef88f730f100c601884ed203d00c680d8f2300623f7c16f901e80633c8c01991e1203600c40078025201a002437182930b8a503c0bb40319e4647848088031001e4032018c0330422211443f86e30a6900360068029804a0022006c03108d20144006901f0052004c7ef984b08be137480b401380a245c4009846b1e45004e148803508be5c8c809400d806211a402880290b8a125c052803b001a0a441e687d90fc21f7c3ed87830f3222f43c389990106004c22f91ed23ea1b7434884d30b26193458f408388be47aa006c497006200340ac846b00263de2006c00d08d6117c7bb400d814a091c234805100521714322800d010505662358f7a814b125c234816b0062014401480a5001e444c69a845f220d0296009984b221100a62348031014a004c901901b072200a42f1846b292242c42198f7e805311a480d910f005236e43ec886d00620e440528013240605ac908829909a642c4b1c8329237100c6234805102b2117c8098031203611ac79191710bda26ec7ef41598062191424f8b692412117c0ac86dd08d64542018c00f048e00c2005c16b001e443c0058051203648440b580eb0012331c9ad81930fbe22f4546920300260ca490481c72371002e028816b01d60024ae5910f20364844858835d06a63adc276819324061f8400580132411064e0528a8b23f501460b5800101a603f4028822d03361604b7e8192833705ac00093cd00a2003c06994c301d603f422f846b00120dbc2268105033603240ce84ed2421067600484ed0339032605080791b3a03241278afa833b0674889419b801204040cc819b033b476c7c191f505d205cc2e5419b8e363e5c25a4199a4221c6c8eb4197851e12d20b5c46b0062058612384ae806300c40b0910122261b7c378846b13c608ea0b0c1610dc61bc40cb942d004a00242358273033605ac27d81910331066e13986f1004a002423585e309fa47dc0ccce6d319905860128009239e0584c258273238e117c00691c282c300948e780090dba1bc40cb816104e5065e012800908d609540c08191069100c6887846b15524acc2358f7f0bc6472c9088273004a002466380a515ae406c1c8849f00622d1c90487972922612c45e90b114b6480a0c0c2d71b3505ae004815902d6405c80d800d02ef117c809416b8012127c900920908be00348f74161a01a127c8e44159a03e127c906410dad8a141a041d211014611ac4f4407fa566602c0078a6c80cb11bc1eb404392224292004c04323ce00242358f8080bb2fbc3784043a42600f4888804300123e0407f84e900ba45b403291cd13ce197413f920f0bde1162032c05d22da13a401e91110086002403f8f8080bb13a401e911101fe00247c0863902c21b5201ec0ff00123e041438255239a407423591e7007a484c03285d30dc2017203fc44902b101960048f8108d6) (ReplayFast.packedGroup 6 0x75a014c071066e18a2010c00f2cd21bc42358025004210a401480930536602c004802d2986075a016c255001e59a4378846b009263fc0a5810f1362058c1e14029801e0084b3486f10056012406b85a52cd2003c235899d015e602c044846103060f8413c96dd065e04d405589930ebe3882010c00f2cd21bc40098cd4803f27645c980a08033009c009c02900aa198c00980d30062006400f84cd00264bc40538009005200cc08086530c9e2904288808515d5007e009801900624bc4053801f00420dd44138032803f007c02e8031001200a402a801908aa00b490383fb3272021c03c864f15f60214881910522162024473402d806200649788a3f0025007e00c803125e2004c00f8a3f0071007e009801900624bc40538021009a007c1ba8117046607640f0802d02d25fc431f80e9043500e6004802900aa00e40de40858062002401482e923a224c413f807b00963dca02ec031001200648ed82e9222500e6018801908aa002486982e9291900c60098031099a00e4b298050807300a40098031099a3914b6298528063004cb6280130012214c06480a90a0d00a629880128043460c00cc01904aa004a00cc0210032003c85191cf238200a4018832b235a059444540318052006400780251fb500860548012803300941b78013003202a4004980b0042015401896691cda04340434031804201541b78013003202a4195800930ce1bc41338235286239b2010c36f0026006400481911d5a0174c3381808033004c004836f0032619c3788180803300241b780130726648c02a96691cda188c11a85dd0c3a08bc09484693016021c28288dd10ba01541ed898f034e29eca9540138032004c33180c12612570c01098a7074a1bc49738099032229fc16c82a30615008600980091b36006406080212b860024370839d2b91008600c802122f6317cae184e9018205bc0048013011a00c437095c9017a0ff41998325076245e476180b680630064010917b18be570c27480090b9a03040b78013011a56fc2238849108a22f4b1080b70f0a0cb41fe9179036e03ea010c46902d6002400c95cb018205bcae1808d06660c948bc8605016e37ac081803111aa00e43db40138032023402a89db2b8600240b78715002645e4010917b0b3e51dc05b86e1064a5722010c08d00aa276c00c95c300421b74234961c80430034010808d00aa276c00c801322f2530c098831b08d200c2010c08d00aa276c00c801322f2570c38a86d305c60ce4a3b917a80270064046805513b6570c004871500261b4c0428f9522f602dc2748c5f0041004e00c808d00aa276cae180130133050c00480c909d227fc8bd40138032023402a89db2b860024a6195cb0dba04c400981430191004e00c8fdf0012572cae184e9002645ea046c019004a23da00cc019072659a42ee802901325decc818019001e00a419b808c80530064b34800f0322026200cc00f003202640c8977902d61bc495980d10842037c1978a1f018a00946b984e90052407a06fc3830131034600c8e590131031604d94bb2019006604c816f048e01cc024846b001e024c01280890236035c37892b317ea514c13c83450032057c7579175018a602c08280d10656413406f947f020647a422d91ce81bf04c480540d18c620d146b98fd925e604a44b9844505720c3c18c831510921b2c3c891db03ba0e14a3b880d15b503160448025001e0cdc0e092f2811b59a41c9829d018a026404681910286034401484e90c3d00a68ed82ed005103466b991d114e63d62062d011203e403479183471fed026602a80d10132003c33180090de24acc6cd409980aa198c00480d1001e0e4c3118d9b018a003404c85111fb208bc1c08a6e818b03441c98055018a188c13f829d2cd2003c33180df01ea0cdc197806703924bca07ac00901a2031406f83371fb235cc07a8f2305da3dca07ac05502f20dcc11a805b0dc245ba06fd0b51e7a429c85183472119034602a80d0818b015406280d18cc60302062c0550cc6037c06880550189037e0688039024605d40b9800f01be267473680c704fe59a4a1880252566472c8af986902d9037e00784f0818b002408980c50a21034606880c1001e40340ba800900aa407c37082070469030606088f681a3015433140c18132002402a917b01a228a406f8fdf01ea04248bc817509020304089ca970c9e2a4a084c0df1fbe02648bd800901ea23ec42288bd01a228a42e795c30dc2588419690fe81eb02640a440df81a202648bd847f133a09fc984917b12624cec03340d181a2002404c917b2b8613a406f8d612cde211445e832501ea43fc4e7833322f103d617589692015037eae184e918be012c3ab827f06465872068c09922f6317c004864f0ca6570c27488e710821e1c068804b0eae09fc521961c81a302648bd80092b8635841999179139e0c9405bd0ff05d6402a04cc099001e11ac00681510a210266006851104e611bc73683371452002402a816b2b8611b40e286231ac205e43708234810f2e64327807880ab026405b942d00aa02dc04c8087004a00240548b6922f2570c27980c880ab02dc04c802529865e7c02a88f70666249c0b540b78132021c012800905ae02dc5b4917b019213bcae140b7810e009405b83370e8102de012808701320024c2980c8815311a40284099822a)))) (q (q (ReplayFast.packedGroup 6 0x1a647f8008809b1dac326856d0099019e326842680cb198c0bb40638022198c00996bb001100a637996cf004e0a1434e8029041901760eb860f11fd0156288804980920062029c76b0ada0f94026c221119223b4a634049802600443318177167d00e60098a86805f087c9f39214805b3b9428840298cde201c46488f50d0e0964303801f855e008415a401580523dc2008d4c3010a01242ac8575002a004400f8333005e07e4026804900220054199802d004a3bfc011c00d00cd007e00883a12812012400880150aea007c04e81870026530c0078333005e281c0888c2308d23e5a00fc155016205fa008c085002250b4497801e8023007c02485750b1e1ddc0118155005a1cbc01c83072c660aec0088093058a121418480688073008c02480850aea0054a61979d090d00b601280528047108c00f80250026005402485750b1e0214a6180232f3a0c1cb198093272e40541688eff005a0284c8e810e805b4c14097809a804700bc211801f004a004c00a80490aea163c2ac808529860dd40118825005a4c1401c402f804a0fc4623402d8c2664bcb678055025d008e00883e0803f009400980150092163c017801f017e11ac01086ef08de00b404485e50de20cb40be804728120f84056810b0156032a00fc025188e00bc02e80150092014c9e787770aea008c04294c300c6095464c801e80c700bc00a8141004a1ddc39d8c4700ba012402993cf0aea008c0fc858f010a530c34f815f070603542378521003d017601280850eee11aca168c470e760e0c34f402f802a0214a6181ac80476384381873a802b00bc07594c30eee0214024858f0aea0054011805d1c5604a462397a30e761c0c246818b03f2018c08894091705018e006801480bb11a4235871507ee0fc402e82f10d6e004c1da800d0026009c075836f00ae32fc652800b00121004bf187730dfe19ec252405d87e20fdc397846908d6003c2ac9145001a00e41d095fb031a4f940ae97ab071a0b9c02e4023802a021400680a0802b00bc07580490aea163c042877729860054c0580a100460fdc1cd990d0ffa0fb4094873b2e06518c08c894324aa333a011d80b005e03ac04294c30046311c05080eb01a602d410c4023814203ac38a8001064a033c004900b1f9a38bc04a9010802b602c017816f001e03ac5fc808529861c54050801500020c9416e80cf20163f3400483631c5d00560428049014200bc1c69409074a03ac2ba858f0eee530c623873b2e06124438280150046250c245806517260a2c28086dd1a8d00be024858f010a1ddc2118087005e056c4d9819113f2008423781ef06860cfc62d86f107e20b4c050809b2d8a5f2c982402f810a01242c78423010e15d42ac94c3005e0154903934b014201e40fc812906860c64069802100c607545488b65161a2dcc1db8b9680c70084550813b14ea030c03a4055af464d641688951098500be04280490846021c2ba8559005e481c61c97a302521cdc1f88063133a0154038830505fa130a038c07103fd00be04280490846021ca6180a100f207e41a1809b01a6008401790a31fd63dc46238173027501e604280490142108ca6183d12d8a033c03c8a751fa211bc378851b182a2be416a8d6680f301e459c8a91161a036c5b9408788d60efc05f40718ca25b3a034c7770122117202ec01302b1014e02497cb1c560472024c049004a1d02024c02500a6530c02480850eee0ccc069873930a613440504053a986012404287770666034c22f85910416511c39c851f18e2064c1314049a86a012404294c300a60174235942d08d20acc1dc83f701a6064c864405d80d2014c02480850eee530c1fb80d300e2021c1b5805d03260282038d4c301a60214182989d18e202e2034c05300920214a6183f7065a511c1b395f1010d014e02480850eee530c02980d3145a50b4206405381420bcc8518069066e10340294049810a1ddca61871500e250bc14483f701a6021ca23874f05f203dc050812d0a2214a4024408781a6026c1b681ff03f65b3c1e18569107901c63bb97c1010a1ddca2383690e721d3c3828703030a5e8ca1a95ef269601c4136826f027200c41df845c80e3530c0698070810b15fc3bb80250e72530c0698399022a0f540098193218901c600981930485017639c8c7101e50156a61895d0073028401c8510809b028428893cd0071012602b8d9115da14440fd8d2d029e074c6bd4039825a049402b81110a5236445768d4b01b900c601480210026619c0b5980b006237bc8f491e5032e429a018c3fb210a444c88281752d1a211443f8534805301cc06380290062004c6f7402d805a012c03980c7005209fc36a803180424402016c02900e6031c0108025011205f40c18031005a44b2018c0250042024c0098073006200e4063843d019a063a01cc03900e6031c2e78029087e210c45a8031004202246f280ad224d00e603980c70b9e00a421f8845117a00c4010912f0e36448c23785bb2c420cb488a403180e6031c0c1817d011200a40108025005b0f846f782cb01563f72014c073018e10f40108025099a047c27484e32506043c897927d005202240c1817d00e6031c21e80ad07c20c0c05582cb0d5660a2014c073018e078cbf9827f134e40f2010c0212cd2003c9594021801e59a4378802108d6009400480292e6a) (q (ReplayFast.packedGroup 6 0x66003822d006600ec00c8145048e000c156827f036e0d640b3835f012e0b2c01280448077000c0c88e6d00a9001e0038031800602fa003c27f006205bc003403188520054123834300060adc15685fb04fe004c018827d182e133401d80252b725b3c0f2403b848e000c19e4031802a091c001827f002624540128bf904961f844238011047e3dcc8e8966f23b500a616189b722ed005e9338d2524d1005619680150002004c00b985f1bdd00561928017004a004c00a81b2802f00a401280168053000c1238394802f091c001801d1eea429c004980b01b1005600182471bea60a46f787e1002a13340938847051a027400b8e171425005e49589ef0a0100562668137133e385c7a1400388d600c400a8183026a05f409e816f0006091c3e08089000e009400b80ad05ee0024055802310ee041c163917e802b11ac00180392e26004c01380250062000c01c804700e600542c18bef01fa022c0148465007606dc1f3809700660116009824700121934037887680770dbc02a8013024601f404f814b03d213fc64e817b0f7e199c60781aa80530094018801501fa18e42378003099a1b54808803b009e002200ac01308de000c01c8073048e005410396cf0de65cec23b802d074e00a2020c931048e00248f4843521e900c6001807300620dbc5f7804107420e74036801300c601c455283b5013e5f8c41c87ab181e308a020c46f0062000c01c839b08ca11ac14f8013008a009c075824700820fec326804f0066034a027c0eb048e11ac89e84650026000c02680f916d61b740514045800600e4009821d0fb21f943c1829f06de015c288810700b2038c029804f086e011429380e680b3004c14f8003020e038c8ee805f22c5014e001810700260a7c12383fb01c6165c8b1404f820e47741329162806311bc018404586961caa001c045002611ac0018073004a0054147800908de01368f280913051011613f80450026009c51b818703120dbc0318073071a0e94038809f00b220d43f4881703ea009c13f82592702021466d95db194101162358a3700e60e740fa804d008a479475782a2808b01cc51b839d0026011402683f5252611acc14846f01c101361478014808b488c51b400384fe011403980030029011613f804b011211bc147828122d60dbc022804d2c3609ec33b968303e2034a026c27f0096057c13f836f009642f40694039804a00440344007802202f4009809f009a006401697850742013c003801301265a5c66e83070a463392003c02d0072004c00c809f009a001c55c95a30165001e01c8013013e00b400c804d2f0a013c2b5952507c620e441887c90ffe0e8400983b5013e024c00c802d0462648cb1982bb02460c7c0e78337065e080c8df8f73235e476c00382fe809f2af40788cd6809b009403440398072004c008802d004e012405e809f29f230bcad18aa48073004c28894f9184500b6027802c805f05cc00a402d809a014c01c8065005e00b2032c05300ca2d3c05e8066805b07f400c802d014e01ec2918087017a0e841188093272e2f645638ee519e9021e029803880f700440298b51046200b405383a101264e5c2918d0e80a7014c0088cfb00a60044566801900ca345c20f8d0280cf0044032801915962f7468b8ee519f10196016895d014d014e00c8013004a05dc646404f805a5c4c053404d8026322a01cc013165d00be0169785014d00b613f80a1009a09fc01c804f005e00b46898acb0c9a02f45ee8053010d013601c827f009a00b201cc27f014200e40178d13169e01ec11180111a2e1dac027864d01de340201cc02f159609fc050402f809e00e401780b504fe00b494980090c9a0044058404d80265024649402f803209fc027802d005e0044566864d25260022017c02f0032013c00880bd00ca2f7a017c04f003200bc05b8067009902de0088d0280cf09fcc54802c8073004413f802d08520e7401c8d15159a2d445118d02807309fc0168429073a0e2405b80b901822d3401c8b0300ce013a060c52904fe00b42148389016e03ac0fe80c102ee013a060cac917b633a42938405029e343410b8cff1a220fe467b40b984fe00b4008860f15922d3468a8bdb19d21014294814f03fa566c67b85731a220fe467f40b784fe5e0401640b5959201ec5a640b1959a01ec5a840a1805a0b3c053404f80263232016c0b70032004403180a7016233ec0969525106a1fa40168073009611bc04480af04b209d404298a719f100b60318011016233ec05b812d2a4a20dc462883910d2006405a80a7017200b467892150956028467c844f0c0e013a058c0110cc6002405b8019016a018c053864d17be340c017824f1a2e0dbc058402d96a200b458140b98022198c00480b70032018c05a8227014e145403d88390f564ef4678864d181e2f7a05bc0190022018c05a8227014e02f4019866300121934288851500f620e43d593bd19e102d60098ab681631dec1a7854f27da102a053c013183901868d691cf0d2613a403040a18cda4c6204eca2d101d026600881d6812b05e40e540618e360182048d1e5093a406a046d69d11c63c8a043c0bd002227dc65580271582339404f81a9198502161bf994480f3009c5618cb719ca107c666407595862cfc03d8c2e80e301c40758009017a004c01380330c9a090a038c0bd1339) (ReplayFast.packedGroup 6 0x16c424879b0bfa005c000c3330652000200ac003001e001c00183a3001e03ac004801d0dba0262001c015000611a413f801f0016470414e915f004a00242e791cf0016008423491c11ee2016c01b86070026009c274966f0f5e118c41f884908ee470c3c1879b026617ccb1a80810e4e149c65a401f80aa000c00a80132d9e0d142348179006200847ba8f831de65284370832f06ca3dba00ac34f0007009400f800b00aa000c19b8255065e002c0b58014803f007c12c8013004e27ac14286f32d9e008c33788f5100e1ffc3d588bf005e1b8c343402f80262cf4379847702f24c42014c02f08d200a2018c46f0019005601e91c1201a01848df40018032001c00080150a6613a4076402f8032001c00b8015139e0032016d4df046246cc1884029803a005c00a80070f260032000c0010201008e34e802c803b0004887401b80020a5a00cc0012209005e0009084802b000487f400d80023d3a005c0012201001e0009112800b00048794003805e428a000c0250002001c01840018002004c01380090ba200541b780050006091c0058469025203f4138852f04a21f7c45e800d073e0e941c786e70dd2018c02a8515106a1fa400b8195161e10944b384e90399005e3038013000e0964c598295003600fc17d8022801b000400584690026001409480fd0a5e15640918607002a0dbc9e680170506004c013800700c601c41da82852fc6027c20c88350fd2205c006401780260072006c01300121744001827104a21f8442387d910160a54006803b0119003600291b123d240441898f8f0262054cae6400b8002005c009802700120054001824701fa002c360800d0149000600980090ba2000c000827104a21f7c45e87e127b20ccc0138015000a00a4234801930160c04717864d1b8d00a60028003048e27a413b802909da37ac081835d2b0100a600181be802b001c01c400b80260014001824704ee27a434983331f2e005438d80a9001609c43078d6e8033004c0028003048e602c6fb90cf236240445aa9838802b004c00182473052408a003c0250032001c00180151ee200141238013056e11a41a780d3123a0fa40e882f5325d00660128019000611a413f801500123dd44d38f22803b000c1238b56802b0094004801d002a00a40ab80290066005401a827f2fee1f84423803bacde38ba019c007048e000c15b8015006a09fcbfb87e10f320d3c31081a3168e118c8ee4029806a09fcbfb87e10f3200541238007000600a423182b68053091c0038013006a09fc2158b470105007600380030322025402480070006064404a85108033091c0038003056d0056003824700062e32003c0eb0012005407e8019000e09fc001801d093a350479c401d803209fc00a83330006001c7b982e9304e279200cc019000f001c13f83a107460e6c0098027020e0124326801100f1001e00a80fd003a004c150827f006a5fdc3ec85d1000e03ac002802700520804324846323d2458c11c91dc8053001c00a8333003a004c150827f006a5fdc3f087990ba20e8c07584630052330c2948040803b007407e8014803b09fc01a97f7000e03ac0028013003a0804013864d009a091c3ef88bd0ba203ac13f80a30d26237a00ec00700260e8c8f2851723d1006600180071ee9005613f81b30006001c7ba801304fe001c00280152362602c2444015a14e001e075800706660e841d18014801711a40cc800a802b004c006801509fa29e200ac0130e8212f2003c015000e006400184691efd006613f801313ca1f7c45e8007000a000c79e8f6f1bd63e0a00bc005025100560758120800f03ac090846904fe00540098005216246e40039210802b00d4009827f04921f643c187db0f0e1f843cc85d113320e84006851102e6117c854400789da1222002c00708d205ac00a80050026001c2348003048e03ac006800918463e5c4f4801112f50056002800708d2000c123832513c600e2002c00708d201440038469048e000c15b801500260ca41d083a3001a29e40758009001a004c234851119860c7402180050a8a45c200ac00708d2091c0018e48800f004c00a8003048e001c13f801701d60ca45fc82290fc24f64423980b0032007470a8f4d032a429c8e893b30bf64cf4273812b1a46478c18b80ba803b001c00b82470652602c009800306aa0eba00cc007002e09fc00180af274a11c200bc27f0061001e0098003048e001c0758329003a602c07f85b901b2100a003c0310066004c0018247000e03ac19482a117f2101a003c02500660054123800700060ab413580170c42006200bc013048e2fe412587df117a00cc00a800700060ab4134965700766574bbd9779002e0d3c04d89d9002208fa01dc429000e091c00182ad04d2004c5fc824b0fbe22f4019834f2d9e005a019c03b008a0ca401940458006058201dc013000e005400182471dde0adc15880eb06520e8c13585e50032595c282920700fe335200cc32107760afc16691692a55005e00a8247029a595c345825d021e1fcc00b4007800e03ac00a8003048e0ca45fc80130032602c019806b1bde06542034033b016004c00182471bde408c01c40198026001c075824717f20ca4001827f00320a8420340198006091c5294007800602fc00380150006091ca61803b006608b400c831f034e076c0a69559104d))) (q (ReplayFast.packedGroup 3 0x440098015004d007e2378004803b00140018a48800b000c009802700220014075800f0012007402e80030026009c002800f01d60024008801597de0e94006800b80ea193401f40058022000c0318013133a02fc11880bd0042056c00e800b0dc60014085802b14e2023c04481b102be26cc49680ab07ba06141e7400581ca000e001816f04fe0e8400a8469002208c405e800503225d8c1c18077003e188430e8025035e008c14e8ead04aa08643b040238016006404d84e9000d007e00183a1069e005600183a12f9e0014b4b816b2839001604980038006003c075827f002a11a415082ab0032001c002800d2cde) (q (ReplayFast.packedGroup 2 0x3ac007801f000200142348003003a003c00c800709d20054004816f003e0034b37884510fe14b41c68013004e018c1b78071076a5f8c41a88171386005c01689cf2b0e326a004c00500060074009802700c60dbc00a8071076a5f8c41a87e901d6002400886070072002c00d4015803a003c00180eb0012) (ReplayFast.packedGroup 1 0x18005073a0002001c001000600141cd800f064a0ccc0258028800b10a40004003a79a00060028469003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36832 : (runProg 6 (evenMask 217) (s36832,get4 s36832 0) p36832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6427 := (m.poolC false [24, 40] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h86 h88 h90 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,Z6934,(R u1 Z3 1)⟩,⟨(R u15 Z731 15),(R Z4482 u103 103),(R (R Z7553 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5159 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),Z6067,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3730,(R Z7035 u122 122),(R Z165 u36 36)⟩,⟨Z972,Z4732,(R Z7686 u122 122),Z972⟩,⟨Z1896,(R Z5304 u120 120),Z1896,Z1896⟩,⟨(R Z2881 u24 24),(R (R Z6350 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z411 1),Z3915,(R (R Z7203 u24 24) u88 88),(R u1 Z411 1)⟩,⟨Z1155,(R Z4905 u86 86),Z1155,Z1155⟩,⟨(R Z2184 u108 108),(R Z5486 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3149,Z6623,Z3149,Z3149⟩⟩,⟨⟨Z599,Z4166,(R (R Z7407 u24 24) u88 88),Z599⟩,⟨Z1413,(R Z5022 u102 102),Z1413,Z1413⟩,⟨(R u112 Z2387 112),(R Z5797 u102 102),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3317,(R (R Z6804 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3587,Z6959,(R u65 Z27 65)⟩,⟨(R u15 Z761 15),Z4534,Z7584,(R u15 Z761 15)⟩,⟨(R Z1653 u88 88),(R Z5197 u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2689 100),Z6117,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R (R Z7082 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1005,(R Z4761 u72 72),(R Z7722 u122 122),Z1005⟩,⟨(R Z1946 u40 40),(R Z5350 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2958 113),Z6402,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4024 u72 72),(R Z7226 u122 122),(R u65 Z452 65)⟩,⟨(R u90 Z1268 90),(R Z4929 u103 103),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2241 u111 111),Z5601,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3198,Z6716,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z634 15),(R Z4254 u86 86),Z7458,(R u15 Z634 15)⟩,⟨(R u90 Z1434 90),(R Z5054 u120 120),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2522 49),(R Z5840 u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3380,Z6840,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z6983,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4612 u102 102) u120 120),(R Z7611 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1734 u36 36),Z5246,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6166 u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z261,Z3827,Z7104,Z261⟩,⟨Z1032,(R (R Z4797 u72 72) u86 86),Z7763,Z1032⟩,⟨Z2116,(R (R (R Z5387 u86 86) u102 102) u120 120),Z2116,Z2116⟩,⟨(R u127 Z3049 127),Z6482,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4080,Z7257,(R u90 Z499 90)⟩,⟨(R (R u90 Z1339 90) u122 122),Z4953,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2318,Z5662,Z2318,Z2318⟩,⟨(R Z3228 u122 122),Z6737,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z683,(R Z4308 u86 86),(R (R Z7502 u24 24) u88 88),Z683⟩,⟨Z1478,(R Z5075 u86 86),Z1478,Z1478⟩,⟨(R u113 Z2540 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,Z6879,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7006,(R u65 Z115 65)⟩,⟨Z934,Z4668,Z7646,Z934⟩,⟨(R u100 Z1847 100),(R (R Z5282 u102 102) u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z6223,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,Z7146,(R u15 Z315 15)⟩,⟨Z1084,(R Z4857 u72 72),(R Z7817 u122 122),Z1084⟩,⟨Z2146,(R (R Z5415 u86 86) u120 120),Z2146,Z2146⟩,⟨(R u44 Z3087 44),Z6570,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4127 u86 86),(R (R Z7309 u24 24) u88 88),(R u79 Z545 79)⟩,⟨Z1382,Z4991,Z1382,Z1382⟩,⟨Z2356,Z5732,Z2356,Z2356⟩,⟨(R u127 Z3259 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z708,Z4428,(R (R Z7525 u24 24) u88 88),Z708⟩,⟨Z1515,Z5116,Z1515,Z1515⟩,⟨(R u113 Z2574 113),Z6022,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3495,Z6904,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3543,Z6940,(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4494,(R (R Z7561 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5164 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,Z6078,Z2652,Z2652⟩⟩,⟨⟨(R u100 Z176 100),Z3738,Z7043,(R u100 Z176 100)⟩,⟨Z979,(R Z4736 u72 72),Z7691,Z979⟩,⟨(R (R Z1920 u102 102) u103 103),Z5312,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6362 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3986 u72 72) u86 86),(R (R Z7207 u24 24) u88 88),(R u1 Z421 1)⟩,⟨(R Z1179 u88 88),Z4910,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,Z5492,Z2189,Z2189⟩,⟨(R u127 Z3154 127),Z6666,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z608,(R Z4178 u120 120),Z7419,Z608⟩,⟨(R u90 Z1421 90),(R Z5027 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5805 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,Z6809,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z6965,(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z4548,Z7591,(R u79 Z785 79)⟩,⟨(R Z1657 u88 88),(R Z5202 u86 86),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2705 49),Z6131,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R (R Z7086 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1012,(R (R Z4775 u72 72) u102 102),Z7730,Z1012⟩,⟨(R Z2001 u40 40),(R (R Z5360 u86 86) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2977,Z6426,Z2977,Z2977⟩⟩,⟨⟨Z481,(R (R Z4038 u72 72) u120 120),Z7234,Z481⟩,⟨(R u90 Z1317 90),(R Z4934 u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2258 44),(R Z5618 u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3203,Z6720,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4278 u86 86) u102 102),(R Z7487 u122 122),(R u79 Z648 79)⟩,⟨Z1438,Z5060,Z1438,Z1438⟩,⟨(R u113 Z2527 113),Z5852,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z6847 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z6989,(R u65 Z64 65)⟩,⟨(R Z885 u26 26),(R Z4622 u103 103),(R Z7622 u122 122),(R Z885 u26 26)⟩,⟨(R u100 Z1752 100),(R Z5255 u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2756,Z6182,Z2756,Z2756⟩⟩,⟨⟨Z269,Z3831,Z7112,Z269⟩,⟨Z1048,(R (R Z4810 u72 72) u120 120),(R Z7768 u122 122),Z1048⟩,⟨Z2134,(R (R (R Z5394 u86 86) u103 103) u120 120),Z2134,Z2134⟩,⟨(R u127 Z3057 127),Z6495,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4092 u103 103),(R Z7271 u122 122),(R u90 Z504 90)⟩,⟨Z1355,Z4959,Z1355,Z1355⟩,⟨Z2328,Z5692,Z2328,Z2328⟩,⟨(R u63 Z3237 63),Z6745,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,Z4322,(R (R Z7508 u24 24) u88 88),Z691⟩,⟨Z1495,(R (R Z5080 u86 86) u103 103),Z1495,Z1495⟩,⟨(R u49 Z2544 49),Z5991,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z6884,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,Z7012,(R u65 Z126 65)⟩,⟨Z948,(R Z4684 u120 120),(R Z7651 u122 122),Z948⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5287 u103 103),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2806,(R (R Z6238 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3875,Z7159,(R u79 Z343 79)⟩,⟨Z1094,(R (R Z4871 u72 72) u102 102),Z7849,Z1094⟩,⟨(R u44 Z2150 44),(R Z5440 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3115,Z6586,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),Z4142,(R (R Z7316 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1390,(R Z4999 u120 120),Z1390,Z1390⟩,⟨Z2366,Z5737,Z2366,Z2366⟩,⟨(R u63 Z3265 63),Z6790,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z714,Z4442,(R (R (R Z7530 u24 24) u88 88) u122 122),Z714⟩,⟨(R Z1525 u26 26),Z5127,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2595 49),Z6031,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3510,Z6908,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R (R Z6949 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R Z4517 u102 102),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u79 Z747 79)⟩,⟨Z1606,Z5173,Z1606,Z1606⟩,⟨(R Z2668 u36 36),Z6091,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z183 100),Z3745,(R (R Z7068 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z986,(R Z4744 u72 72),(R Z7696 u122 122),Z986⟩,⟨Z1931,(R Z5325 u86 86),Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4002 u72 72),(R (R Z7213 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R Z1256 u26 26),Z4919,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2198 44),(R Z5500 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3165 127),Z6694,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4188,(R Z7433 u122 122),(R Z615 u108 108)⟩,⟨Z1425,(R Z5035 u103 103),Z1425,Z1425⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R (R Z5814 u102 102) u120 120),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨Z3328,Z6815,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z6971,(R u1 Z36 1)⟩,⟨(R u112 (R u79 Z791 79) 112),(R (R Z4592 u102 102) u103 103),Z7597,(R u112 (R u79 Z791 79) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5213 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),Z6139,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3800,(R (R Z7092 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1019 u88 88),(R (R Z4781 u72 72) u120 120),Z7739,(R Z1019 u88 88)⟩,⟨Z2104,(R Z5366 u86 86),Z2104,Z2104⟩,⟨(R Z2989 u26 26),Z6438,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4048 u72 72),Z7238,(R Z485 u26 26)⟩,⟨(R u90 Z1325 90),(R Z4939 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5635 u120 120),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3217,Z6725,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z659 79),(R Z4288 u86 86),(R (R Z7491 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1447,(R Z5065 u103 103),Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z5954,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,Z6857,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,Z6993,(R u65 Z68 65)⟩,⟨(R Z889 u26 26),(R (R Z4638 u103 103) u120 120),(R Z7631 u122 122),(R Z889 u26 26)⟩,⟨(R Z1786 u36 36),Z5262,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2769,Z6198,Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3845,Z7126,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1070 u86 86),(R (R Z4829 u72 72) u102 102),Z7791,(R Z1070 u86 86)⟩,⟨(R u44 Z2138 44),(R Z5398 u86 86),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3068,Z6527,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z519 15),Z4104,Z7288,(R u15 Z519 15)⟩,⟨Z1366,Z4965,Z1366,Z1366⟩,⟨(R Z2343 u111 111),(R Z5718 u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3248 127),Z6751,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,Z4348,(R (R Z7512 u24 24) u88 88),Z695⟩,⟨Z1500,(R (R Z5085 u86 86) u120 120),Z1500,Z1500⟩,⟨(R u49 Z2548 49),Z5999,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,Z6889,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,Z7023,(R u65 Z130 65)⟩,⟨Z960,(R Z4700 u120 120),(R Z7666 u122 122),Z960⟩,⟨(R (R u100 Z1868 100) u108 108),Z5292,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2823 63),Z6306,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3880,Z7168,(R Z374 u24 24)⟩,⟨(R Z1098 u24 24),(R (R Z4882 u72 72) u103 103),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2154,(R (R Z5473 u102 102) u103 103),Z2154,Z2154⟩,⟨(R (R Z3121 u108 108) u122 122),Z6591,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z579,(R Z4153 u102 102),(R Z7331 u122 122),Z579⟩,⟨Z1399,(R Z5004 u103 103),Z1399,Z1399⟩,⟨(R Z2371 u48 48),(R Z5751 u120 120),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3271 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z718,(R Z4460 u120 120),(R (R Z7536 u24 24) u88 88),Z718⟩,⟨(R u90 Z1533 90),Z5137,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2606 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3524,Z6914,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R (R Z6955 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z752 79),(R Z4522 u103 103),Z7570,(R u79 Z752 79)⟩,⟨Z1629,Z5181,Z1629,Z1629⟩,⟨(R Z2673 u36 36),Z6103,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3756,Z7074,(R u1 Z199 1)⟩,⟨Z998,(R Z4751 u72 72),Z7706,Z998⟩,⟨Z1941,(R (R Z5343 u86 86) u102 102),Z1941,Z1941⟩,⟨(R u113 Z2952 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4016 u72 72) u102 102),Z7219,(R u65 Z446 65)⟩,⟨(R u90 Z1262 90),Z4924,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z5589 u102 102),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3194,(R Z6710 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),Z4212,Z7440,(R u15 Z621 15)⟩,⟨Z1430,Z5041,Z1430,Z1430⟩,⟨(R u49 Z2514 49),(R (R Z5820 u103 103) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,Z6829,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z6979,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4600 u102 102),(R Z7604 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5238 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),Z6158,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3816,Z7098,Z249⟩,⟨Z1023,(R (R Z4788 u72 72) u86 86),(R Z7747 u122 122),Z1023⟩,⟨Z2110,(R (R (R Z5382 u86 86) u102 102) u103 103),Z2110,Z2110⟩,⟨(R u63 Z3024 63),Z6454,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4060 u86 86),Z7253,(R u90 Z495 90)⟩,⟨(R u90 Z1335 90),(R Z4945 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2301,Z5652,Z2301,Z2301⟩,⟨(R Z3224 u122 122),(R Z6730 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z676,(R Z4296 u86 86),(R (R Z7498 u24 24) u88 88),Z676⟩,⟨Z1464,(R Z5070 u120 120),Z1464,Z1464⟩,⟨(R u113 Z2535 113),Z5962,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z6862 u122 122),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z6999,Z88⟩,⟨Z917,(R Z4648 u103 103),Z7640,Z917⟩,⟨(R u100 Z1799 100),Z5267,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2776,Z6210,Z2776,Z2776⟩⟩,⟨⟨Z300,Z3854,Z7133,Z300⟩,⟨Z1075,(R Z4842 u72 72),Z7806,Z1075⟩,⟨Z2142,(R (R Z5405 u86 86) u120 120),Z2142,Z2142⟩,⟨Z3082,Z6558,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z531 15),Z4120,(R (R Z7293 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1371,Z4984,Z1371,Z1371⟩,⟨Z2348,(R Z5723 u102 102),Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z6764,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z703,Z4364,(R (R Z7520 u24 24) u88 88),Z703⟩,⟨Z1508,Z5096,Z1508,Z1508⟩,⟨(R u113 Z2568 113),Z6015,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3488,Z6899,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z153,Z3724,Z7031,Z153⟩,⟨Z966,(R Z4722 u120 120),Z7682,Z966⟩,⟨Z1875,Z5297,Z1875,Z1875⟩,⟨(R (R Z2855 u103 103) u120 120),Z6318,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3884,Z7190,(R (R Z378 u24 24) u40 40)⟩,⟨Z1141,(R Z4887 u72 72),Z1141,Z1141⟩,⟨Z2169,(R Z5479 u102 102),Z2169,Z2169⟩,⟨(R u63 Z3127 63),Z6607,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4158 u103 103),(R Z7387 u122 122),(R u44 Z585 44)⟩,⟨Z1403,(R Z5009 u120 120),Z1403,Z1403⟩,⟨Z2380,(R (R Z5791 u102 102) u103 103),Z2380,Z2380⟩,⟨(R u127 Z3294 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z722,Z4470,(R (R Z7542 u24 24) u88 88),Z722⟩,⟨Z1542,Z5146,Z1542,Z1542⟩,⟨(R u113 Z2622 113),Z6055,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3531,Z6921,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,Z6935,(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4488,(R (R Z7554 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5160 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6069,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3732,(R Z7036 u122 122),(R Z166 u36 36)⟩,⟨Z973,(R Z4733 u72 72),(R Z7687 u122 122),Z973⟩,⟨Z1897,Z5305,Z1897,Z1897⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6354 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3976 u72 72),(R (R Z7204 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1167,Z4906,Z1167,Z1167⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5487 u103 103),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3151 127),(R Z6626 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z602,Z4168,(R (R Z7408 u24 24) u88 88),Z602⟩,⟨Z1414,(R Z5023 u102 102),Z1414,Z1414⟩,⟨(R u112 Z2390 112),(R (R Z5799 u102 102) u120 120),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3318,(R (R (R Z6805 u24 24) u88 88) u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z6960,(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4536,Z7585,(R u15 Z763 15)⟩,⟨(R Z1654 u88 88),(R (R Z5199 u86 86) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2693 100),Z6118,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R (R Z7083 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1006,(R Z4766 u72 72),Z7727,Z1006⟩,⟨(R Z1947 u40 40),(R Z5352 u86 86),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2961 u122 122),Z6414,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z459,(R Z4028 u72 72),Z7227,Z459⟩,⟨Z1287,Z4930,Z1287,Z1287⟩,⟨(R u44 Z2245 44),(R Z5605 u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3199,(R (R Z6717 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),(R Z4262 u86 86),(R Z7460 u122 122),(R u79 Z645 79)⟩,⟨(R u90 Z1435 90),(R Z5055 u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2524 49),(R Z5844 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,Z6842,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z6984,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4616 u102 102),Z7619,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1735 u36 36),Z5247,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2750,Z6171,Z2750,Z2750⟩⟩,⟨⟨Z262,Z3828,(R Z7106 u122 122),Z262⟩,⟨Z1037,(R (R Z4798 u72 72) u86 86),(R Z7765 u122 122),Z1037⟩,⟨Z2130,(R (R Z5388 u86 86) u102 102),Z2130,Z2130⟩,⟨(R u127 Z3050 127),Z6486,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4085 u102 102),Z7262,(R u90 Z501 90)⟩,⟨(R (R u90 Z1340 90) u122 122),Z4954,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2319,(R Z5673 u102 102),Z2319,Z2319⟩,⟨(R Z3229 u122 122),Z6738,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z688,(R Z4310 u86 86),(R (R Z7503 u24 24) u88 88),Z688⟩,⟨Z1482,(R Z5076 u86 86),Z1482,Z1482⟩,⟨Z2541,Z5978,Z2541,Z2541⟩,⟨Z3452,Z6881,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,Z7007,(R u65 Z116 65)⟩,⟨Z935,Z4672,Z7648,Z935⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5283 u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6226,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z318 15),Z3872,Z7148,(R u15 Z318 15)⟩,⟨Z1085,(R Z4858 u72 72),Z7837,Z1085⟩,⟨(R u44 Z2147 44),(R (R Z5416 u86 86) u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3091 44),Z6571,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4128 u86 86),(R (R Z7310 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1383,(R Z4993 u102 102),Z1383,Z1383⟩,⟨Z2357,Z5733,Z2357,Z2357⟩,⟨(R u127 Z3261 127),Z6780,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,(R Z4434 u102 102),(R (R Z7527 u24 24) u88 88),Z710⟩,⟨Z1516,(R Z5118 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2577 113),Z6023,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3496,Z6905,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R (R Z6946 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R Z4502 u120 120),(R (R Z7562 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5165 u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2656,Z6079,Z2656,Z2656⟩⟩,⟨⟨(R u100 Z177 100),Z3739,Z7050,(R u100 Z177 100)⟩,⟨Z980,(R Z4738 u72 72),Z7693,Z980⟩,⟨(R Z1922 u102 102),(R Z5316 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,(R (R Z6363 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z3988 u72 72) u86 86),(R (R Z7209 u24 24) u88 88),(R u1 Z424 1)⟩,⟨(R Z1180 u88 88),(R Z4912 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2191 44),Z5493,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3162 127),Z6667,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z612,(R Z4180 u120 120),Z7420,Z612⟩,⟨(R u90 Z1422 90),(R Z5028 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5806 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,Z6810,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3598,Z6967,(R u65 Z32 65)⟩,⟨(R u79 Z787 79),Z4550,Z7594,(R u79 Z787 79)⟩,⟨Z1659,(R (R Z5205 u86 86) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2706 49),Z6134,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R (R Z7087 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1016,(R Z4777 u72 72),(R Z7731 u122 122),Z1016⟩,⟨(R Z2002 u40 40),(R Z5361 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2986,Z6427,Z2986,Z2986⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4040 u72 72) u120 120),Z7235,(R Z482 u26 26)⟩,⟨(R u90 Z1319 90),Z4935,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),(R Z5619 u102 102),(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨Z3211,Z6721,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4280 u86 86) u102 102),(R Z7488 u122 122),(R u79 Z656 79)⟩,⟨Z1439,Z5061,Z1439,Z1439⟩,⟨(R u113 Z2528 113),Z5855,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,Z6848,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z6990,(R u65 Z65 65)⟩,⟨(R Z886 u26 26),(R Z4624 u103 103),Z7627,(R Z886 u26 26)⟩,⟨(R u100 Z1753 100),Z5257,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2761,Z6187,Z2761,Z2761⟩⟩,⟨⟨Z272,Z3832,Z7115,Z272⟩,⟨Z1063,(R Z4811 u72 72),Z7774,Z1063⟩,⟨Z2135,(R (R Z5395 u86 86) u103 103),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6498,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z507,Z4096,Z7280,Z507⟩,⟨Z1356,Z4960,Z1356,Z1356⟩,⟨Z2329,Z5700,Z2329,Z2329⟩,⟨(R u63 Z3238 63),Z6746,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z692,(R Z4334 u102 102),(R (R Z7509 u24 24) u88 88),Z692⟩,⟨Z1496,(R Z5081 u86 86),Z1496,Z1496⟩,⟨(R u49 Z2545 49),Z5994,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z6886,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,Z7013,(R u65 Z127 65)⟩,⟨Z950,Z4688,Z7657,Z950⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5289 u103 103) u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u63 Z2808 63),(R (R Z6294 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3877,Z7160,(R (R Z349 u72 72) u103 103)⟩,⟨Z1095,(R (R (R Z4873 u72 72) u102 102) u120 120),(R Z7850 u122 122),Z1095⟩,⟨(R u44 Z2151 44),Z5447,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6587,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4144,(R (R Z7317 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1392,Z5000,Z1392,Z1392⟩,⟨Z2367,Z5741,Z2367,Z2367⟩,⟨(R u63 Z3266 63),Z6791,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z715,Z4444,(R (R Z7531 u24 24) u88 88),Z715⟩,⟨(R u90 Z1527 90),(R Z5129 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2596 49),Z6034,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3517,Z6909,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3561,(R (R Z6950 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z4518 u102 102),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u79 Z748 79)⟩,⟨Z1618,(R Z5175 u120 120),Z1618,Z1618⟩,⟨(R Z2670 u36 36),Z6095,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u100 Z187 100),Z3746,Z7069,(R u100 Z187 100)⟩,⟨Z990,(R (R Z4748 u72 72) u120 120),Z7697,Z990⟩,⟨Z1932,(R Z5326 u86 86),Z1932,Z1932⟩,⟨(R u49 Z2921 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4006 u72 72),(R (R (R Z7214 u24 24) u88 88) u122 122),(R u65 Z437 65)⟩,⟨(R Z1257 u26 26),Z4920,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2199 44),(R Z5506 u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u127 Z3166 127),Z6695,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4189 u86 86),Z7434,(R Z616 u108 108)⟩,⟨Z1426,Z5037,Z1426,Z1426⟩,⟨(R u49 Z2509 49),(R (R Z5815 u102 102) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,Z6816,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z6972,(R u1 Z37 1)⟩,⟨(R u112 (R u79 Z794 79) 112),(R Z4594 u102 102),Z7599,(R u112 (R u79 Z794 79) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5215,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),Z6146,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R (R Z7093 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1020,(R Z4782 u72 72),(R Z7740 u122 122),Z1020⟩,⟨Z2105,(R (R Z5370 u86 86) u120 120),Z2105,Z2105⟩,⟨(R Z2990 u26 26),Z6442,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z486,Z4050,Z7240,Z486⟩,⟨(R u90 Z1326 90),(R Z4940 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z5636,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3218,Z6727,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z660 79),(R Z4290 u86 86),(R (R Z7493 u24 24) u88 88),(R u79 Z660 79)⟩,⟨Z1452,Z5066,Z1452,Z1452⟩,⟨(R u113 Z2532 113),Z5955,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,Z6859,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,Z6995,(R u65 Z69 65)⟩,⟨(R u90 Z904 90),(R (R Z4640 u103 103) u120 120),Z7633,(R u90 Z904 90)⟩,⟨(R Z1787 u36 36),Z5263,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2773,Z6199,Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3847,(R Z7127 u122 122),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R Z1071 u86 86),(R Z4831 u72 72),(R Z7795 u122 122),(R Z1071 u86 86)⟩,⟨(R u44 Z2139 44),(R (R Z5400 u86 86) u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3071,Z6535,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z524 15),(R Z4110 u120 120),Z7290,(R u15 Z524 15)⟩,⟨Z1367,Z4979,Z1367,Z1367⟩,⟨(R Z2344 u111 111),(R Z5719 u102 102),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3249 127),Z6754,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z696,Z4350,(R (R Z7514 u24 24) u88 88),Z696⟩,⟨Z1502,(R Z5086 u86 86),Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z6006,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,Z6891,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3704,Z7024,Z141⟩,⟨Z962,Z4704,Z7674,Z962⟩,⟨Z1871,Z5293,Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z6311,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3881,(R (R Z7174 u24 24) u88 88),(R Z375 u40 40)⟩,⟨(R Z1100 u24 24),(R Z4883 u72 72),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2155,(R Z5474 u102 102),Z2155,Z2155⟩,⟨(R Z3122 u108 108),Z6594,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4154 u102 102),Z7343,(R u44 Z580 44)⟩,⟨Z1400,Z5005,Z1400,Z1400⟩,⟨(R u112 Z2375 112),Z5752,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3273 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,Z4464,(R (R Z7537 u24 24) u88 88),Z719⟩,⟨Z1536,(R Z5139 u102 102),Z1536,Z1536⟩,⟨(R u49 Z2610 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,Z6915,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3579,(R (R Z6956 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4524 u103 103),Z7574,(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1630 u24 24),Z5192,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u100 Z2681 100),Z6110,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,Z7076,(R u1 Z200 1)⟩,⟨Z999,(R (R Z4752 u72 72) u86 86),Z7709,Z999⟩,⟨Z1942,(R Z5345 u86 86),Z1942,Z1942⟩,⟨(R u113 Z2953 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4018 u72 72) u103 103),Z7221,(R u65 Z447 65)⟩,⟨(R u90 Z1264 90),Z4925,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2237 u108 108) u111 111),Z5591,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3195,Z6713,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),(R Z4218 u102 102),Z7441,(R u15 Z622 15)⟩,⟨(R u90 Z1431 90),Z5045,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2515 49),(R Z5821 u103 103),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,Z6835,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z6980,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4602 u102 102),Z7606,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5240,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z6159,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z251,Z3817,Z7099,Z251⟩,⟨Z1025,(R (R (R Z4790 u72 72) u86 86) u102 102),Z7755,Z1025⟩,⟨Z2112,(R (R Z5383 u86 86) u102 102),Z2112,Z2112⟩,⟨(R u63 Z3025 63),Z6458,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z496,Z4072,Z7254,Z496⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z4949 u86 86) u120 120),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2314,(R Z5654 u102 102),Z2314,Z2314⟩,⟨(R Z3225 u122 122),Z6731,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z677,(R (R Z4302 u86 86) u120 120),(R (R Z7499 u24 24) u88 88),Z677⟩,⟨Z1465,Z5071,Z1465,Z1465⟩,⟨(R u113 Z2536 113),Z5970,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,Z6872,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R Z7000 u122 122),(R u1 Z91 1)⟩,⟨Z922,Z4652,Z7641,Z922⟩,⟨(R u100 Z1800 100),(R (R Z5277 u102 102) u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2778,Z6211,Z2778,Z2778⟩⟩,⟨⟨(R u15 Z302 15),Z3860,Z7134,(R u15 Z302 15)⟩,⟨Z1081,(R Z4847 u72 72),(R Z7807 u122 122),Z1081⟩,⟨Z2143,(R Z5406 u86 86),Z2143,Z2143⟩,⟨(R u44 Z3083 44),Z6559,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4122,Z7296,(R u79 Z539 79)⟩,⟨Z1375,(R Z4988 u120 120),Z1375,Z1375⟩,⟨Z2353,(R Z5724 u102 102),Z2353,Z2353⟩,⟨(R u127 Z3254 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,Z4366,(R (R (R Z7521 u24 24) u88 88) u122 122),Z704⟩,⟨Z1509,(R Z5099 u120 120),Z1509,Z1509⟩,⟨(R u113 Z2570 113),Z6017,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,Z6901,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3725,Z7032,Z158⟩,⟨Z967,(R Z4724 u120 120),Z7683,Z967⟩,⟨Z1892,Z5298,Z1892,Z1892⟩,⟨Z2860,Z6326,Z2860,Z2860⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3885,Z7191,(R (R Z379 u24 24) u40 40)⟩,⟨Z1142,(R Z4888 u72 72),Z1142,Z1142⟩,⟨Z2171,(R Z5480 u102 102),Z2171,Z2171⟩,⟨(R u63 Z3128 63),Z6615,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,(R Z4160 u103 103),(R (R Z7399 u24 24) u88 88),Z586⟩,⟨Z1404,Z5010,Z1404,Z1404⟩,⟨Z2381,(R (R Z5794 u102 102) u103 103),Z2381,Z2381⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z6800 u24 24) u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z723,Z4472,(R (R Z7543 u24 24) u88 88),Z723⟩,⟨(R u90 Z1545 90),Z5147,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2624 113),Z6059,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3533,Z6929,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,Z6936,(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z4490,(R (R Z7555 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5162 u102 102) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6070,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3733,(R (R Z7039 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z974,(R Z4734 u72 72),Z7688,Z974⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z5310 u120 120),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6358 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3978 u72 72),(R (R Z7205 u24 24) u88 88),(R u1 Z415 1)⟩,⟨(R Z1176 u88 88),Z4908,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5489,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3152 127),Z6662,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z603,Z4170,(R (R Z7409 u24 24) u88 88),Z603⟩,⟨(R Z1417 u26 26),(R Z5024 u102 102),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R Z2399 u102 102),(R Z5800 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,Z6961,(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R Z4542 u120 120),Z7586,(R u15 Z764 15)⟩,⟨Z1655,(R (R Z5200 u86 86) u103 103),Z1655,Z1655⟩,⟨(R Z2695 u120 120),Z6119,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,(R (R Z7084 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1010,(R (R Z4768 u72 72) u86 86),Z7728,Z1010⟩,⟨Z1989,(R (R Z5354 u86 86) u102 102),Z1989,Z1989⟩,⟨Z2966,Z6418,Z2966,Z2966⟩⟩,⟨⟨Z472,(R Z4030 u72 72),Z7228,Z472⟩,⟨(R u90 Z1315 90),Z4931,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2246 44),Z5606,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3200,Z6718,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),(R Z4266 u86 86),(R Z7478 u122 122),(R u79 Z646 79)⟩,⟨(R u90 Z1436 90),Z5056,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2525 113),(R Z5850 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,Z6844,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z6986,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4618 u102 102),Z7620,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1736 u36 36),(R Z5249 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2753,Z6174,Z2753,Z2753⟩⟩,⟨⟨Z263,Z3829,Z7107,Z263⟩,⟨Z1045,(R Z4806 u72 72),Z7766,Z1045⟩,⟨Z2131,(R (R Z5389 u86 86) u102 102),Z2131,Z2131⟩,⟨(R u127 Z3051 127),Z6487,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4086 u102 102),Z7268,(R u90 Z502 90)⟩,⟨Z1341,Z4955,Z1341,Z1341⟩,⟨Z2326,(R Z5690 u120 120),Z2326,Z2326⟩,⟨(R u63 Z3232 63),Z6742,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z689,(R Z4312 u86 86),(R (R Z7504 u24 24) u88 88),Z689⟩,⟨Z1491,(R Z5077 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2542 49),Z5982,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,(R Z6882 u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7008 u122 122),(R u65 Z117 65)⟩,⟨Z940,Z4676,Z7649,Z940⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5284 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6227,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,Z7149,(R u15 Z320 15)⟩,⟨Z1086,(R (R Z4869 u72 72) u102 102),(R Z7839 u122 122),Z1086⟩,⟨(R u44 Z2148 44),(R Z5417 u86 86),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3093,Z6578,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),Z4138,(R (R Z7311 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1388,Z4995,Z1388,Z1388⟩,⟨Z2358,(R Z5735 u120 120),Z2358,Z2358⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6783,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z711,(R Z4436 u102 102),(R (R Z7528 u24 24) u88 88),Z711⟩,⟨Z1520,Z5120,Z1520,Z1520⟩,⟨(R Z2593 u122 122),(R Z6026 u122 122),(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3498,Z6906,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3557,(R (R Z6947 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z744 79),Z4508,(R (R (R Z7563 u24 24) u88 88) u122 122),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5170 u103 103),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,Z6087,Z2658,Z2658⟩⟩,⟨⟨Z181,Z3741,(R (R Z7054 u24 24) u88 88),Z181⟩,⟨Z984,(R Z4740 u72 72),Z7694,Z984⟩,⟨Z1929,(R (R Z5318 u86 86) u102 102),Z1929,Z1929⟩,⟨(R u49 Z2914 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3992 u72 72),(R (R Z7211 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1181,Z4914,Z1181,Z1181⟩,⟨(R u44 Z2192 44),(R Z5496 u120 120),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3163 127),(R Z6670 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z613 u108 108),Z4184,Z7423,(R Z613 u108 108)⟩,⟨(R u90 Z1423 90),(R Z5029 u103 103),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u112 (R u104 Z2494 104) 112),(R (R Z5808 u102 102) u120 120),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,⟨Z3325,Z6812,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,Z6968,(R u65 Z34 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4552,Z7595,(R u112 (R u79 Z788 79) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5206 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6135,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,(R (R Z7089 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1017 u88 88),(R Z4778 u72 72),(R Z7732 u122 122),(R Z1017 u88 88)⟩,⟨Z2083,(R Z5362 u86 86),Z2083,Z2083⟩,⟨(R Z2987 u26 26),Z6434,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4044 u72 72),Z7236,(R Z483 u26 26)⟩,⟨(R u90 Z1320 90),Z4936,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),(R Z5623 u102 102),(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3212,Z6722,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4282 u86 86) u103 103),(R (R Z7489 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1440,Z5062,Z1440,Z1440⟩,⟨(R u113 Z2529 113),(R Z5872 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,Z6854,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R Z6991 u122 122),(R u65 Z66 65)⟩,⟨Z887,(R Z4626 u103 103),(R Z7629 u122 122),Z887⟩,⟨(R Z1763 u102 102),(R Z5259 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2767,Z6194,Z2767,Z2767⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3842,(R Z7117 u122 122),(R (R Z294 u72 72) u86 86)⟩,⟨Z1064,(R Z4812 u72 72),(R Z7775 u122 122),Z1064⟩,⟨Z2136,(R (R Z5396 u86 86) u103 103),Z2136,Z2136⟩,⟨(R u127 Z3062 127),Z6522,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,Z4098,(R Z7282 u122 122),Z512⟩,⟨Z1361,(R Z4963 u120 120),Z1361,Z1361⟩,⟨Z2330,Z5707,Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R Z6747 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,(R Z4336 u102 102),(R (R Z7510 u24 24) u88 88),Z693⟩,⟨Z1497,(R Z5082 u86 86),Z1497,Z1497⟩,⟨(R u49 Z2546 49),Z5995,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,(R (R Z6887 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,Z7014,(R u65 Z128 65)⟩,⟨Z951,Z4692,Z7663,Z951⟩,⟨(R u100 Z1860 100),(R Z5290 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2814 63),Z6298,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z354,Z3878,Z7161,Z354⟩,⟨Z1096,(R (R Z4874 u72 72) u102 102),(R Z7851 u122 122),Z1096⟩,⟨(R u44 Z2152 44),(R Z5455 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3119 u122 122),Z6589,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z562,Z4146,(R (R Z7318 u24 24) u88 88),Z562⟩,⟨Z1393,Z5001,Z1393,Z1393⟩,⟨Z2368,Z5746,Z2368,Z2368⟩,⟨(R u63 Z3268 63),(R Z6792 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z716,Z4448,(R (R Z7533 u24 24) u88 88),Z716⟩,⟨Z1530,Z5131,Z1530,Z1530⟩,⟨(R u49 Z2597 49),Z6035,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3521,Z6911,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z6951 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z749 79),(R Z4519 u102 102),Z7568,(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z5176,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2671 u36 36),(R Z6098 u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z188 u72 72),Z3747,Z7072,(R Z188 u72 72)⟩,⟨(R Z995 u24 24),(R Z4749 u72 72),Z7702,(R Z995 u24 24)⟩,⟨Z1933,(R Z5340 u86 86),Z1933,Z1933⟩,⟨(R u49 Z2929 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4008 u72 72),Z7215,(R u65 Z440 65)⟩,⟨(R Z1259 u26 26),(R Z4921 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2215,(R Z5507 u120 120),Z2215,Z2215⟩,⟨Z3177,Z6703,Z3177,Z3177⟩⟩,⟨⟨(R Z617 u108 108),(R Z4190 u86 86),Z7435,(R Z617 u108 108)⟩,⟨Z1428,(R Z5039 u120 120),Z1428,Z1428⟩,⟨(R u49 Z2511 49),(R Z5816 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z6817 u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,Z6974,(R u1 Z38 1)⟩,⟨Z811,(R Z4596 u102 102),Z7601,Z811⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5220,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),Z6147,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3813,(R (R (R Z7094 u24 24) u88 88) u122 122),Z244⟩,⟨(R Z1021 u88 88),(R Z4783 u72 72),Z7742,(R Z1021 u88 88)⟩,⟨Z2107,(R Z5371 u86 86),Z2107,Z2107⟩,⟨(R Z2991 u26 26),(R Z6446 u122 122),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4052,Z7246,(R u90 Z488 90)⟩,⟨(R u90 Z1328 90),(R Z4941 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z5637,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨Z3219,Z6728,Z3219,Z3219⟩⟩,⟨⟨Z669,(R Z4292 u86 86),(R (R Z7495 u24 24) u88 88),Z669⟩,⟨Z1454,Z5067,Z1454,Z1454⟩,⟨(R u113 Z2533 113),Z5958,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,Z6860,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z6997,(R u65 Z70 65)⟩,⟨(R u90 Z905 90),(R Z4644 u103 103),Z7635,(R u90 Z905 90)⟩,⟨(R Z1788 u36 36),(R Z5265 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2774,Z6202,Z2774,Z2774⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3848,Z7129,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R Z4836 u72 72),(R Z7796 u122 122),(R Z1072 u86 86)⟩,⟨(R u44 Z2140 44),(R Z5401 u86 86),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3073,Z6539,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z525 15),(R Z4112 u120 120),(R Z7291 u122 122),(R u15 Z525 15)⟩,⟨Z1369,Z4980,Z1369,Z1369⟩,⟨(R Z2345 u111 111),(R Z5720 u102 102),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3250 127),Z6756,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z697,Z4352,(R (R Z7518 u24 24) u88 88),Z697⟩,⟨Z1503,(R Z5087 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2550 49),Z6007,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,Z6893,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3706,Z7025,Z146⟩,⟨Z964,Z4706,Z7675,Z964⟩,⟨Z1873,(R Z5295 u120 120),Z1873,Z1873⟩,⟨(R u127 Z2847 127),Z6314,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3882,Z7177,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1102 u24 24),(R Z4884 u72 72),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2156,(R Z5475 u102 102),Z2156,Z2156⟩,⟨(R (R Z3123 u108 108) u122 122),Z6595,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4155 u102 102),Z7344,(R u44 Z581 44)⟩,⟨Z1401,Z5006,Z1401,Z1401⟩,⟨(R u112 Z2377 112),(R (R Z5789 u102 102) u103 103),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3291 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z720,Z4466,(R (R (R Z7538 u24 24) u88 88) u122 122),Z720⟩,⟨(R u90 Z1538 90),Z5141,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2619,Z6050,Z2619,Z2619⟩,⟨Z3527,(R Z6916 u122 122),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R (R Z6957 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z4528,Z7575,(R u15 Z759 15)⟩,⟨(R Z1631 u24 24),(R Z5193 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u100 Z2683 100),Z6111,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,Z7078,(R u1 Z201 1)⟩,⟨Z1000,(R Z4757 u72 72),Z7710,Z1000⟩,⟨Z1943,(R Z5346 u86 86),Z1943,Z1943⟩,⟨(R u113 Z2955 113),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4020 u72 72) u103 103),Z7223,(R u65 Z449 65)⟩,⟨(R u90 Z1265 90),Z4926,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2238 u108 108) u111 111),Z5597,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3196,Z6714,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z630 15),(R Z4220 u102 102),Z7442,(R u15 Z630 15)⟩,⟨(R u90 Z1432 90),Z5049,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2518 49),(R Z5822 u103 103),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,Z6836,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R Z6981 u122 122),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4604 u102 102),Z7608,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1712,(R Z5244 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6162,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z256,Z3823,Z7101,Z256⟩,⟨Z1026,(R (R Z4792 u72 72) u86 86),Z7757,Z1026⟩,⟨Z2113,(R (R Z5384 u86 86) u102 102),Z2113,Z2113⟩,⟨(R u63 Z3037 63),Z6459,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4074,Z7255,(R u90 Z497 90)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z4950 u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨Z2316,Z5656,Z2316,Z2316⟩,⟨(R Z3226 u122 122),(R (R Z6734 u24 24) u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z681,(R (R Z4304 u86 86) u120 120),(R (R (R Z7500 u24 24) u88 88) u122 122),Z681⟩,⟨Z1470,Z5072,Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R (R Z5973 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,(R Z6873 u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,Z7001,(R u1 Z92 1)⟩,⟨Z925,Z4656,(R Z7642 u122 122),Z925⟩,⟨(R Z1817 u103 103),(R Z5278 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6219,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,Z7135,(R u15 Z308 15)⟩,⟨Z1082,(R (R Z4850 u72 72) u102 102),Z7812,Z1082⟩,⟨Z2144,(R Z5407 u86 86),Z2144,Z2144⟩,⟨(R u44 Z3085 44),Z6563,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z543 79),Z4124,(R (R Z7307 u24 24) u88 88),(R u79 Z543 79)⟩,⟨Z1376,Z4989,Z1376,Z1376⟩,⟨Z2354,(R Z5725 u103 103),Z2354,Z2354⟩,⟨(R u127 Z3256 127),Z6766,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z705,Z4368,(R (R Z7522 u24 24) u88 88),Z705⟩,⟨Z1510,Z5100,Z1510,Z1510⟩,⟨(R u113 Z2571 113),Z6018,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3491,Z6902,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3726,(R Z7033 u122 122),(R Z163 u36 36)⟩,⟨Z969,(R Z4726 u120 120),(R Z7684 u122 122),Z969⟩,⟨Z1893,(R Z5300 u120 120),Z1893,Z1893⟩,⟨Z2870,Z6338,Z2870,Z2870⟩⟩,⟨⟨Z406,Z3886,Z7192,Z406⟩,⟨(R Z1153 u24 24),(R (R Z4902 u72 72) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2180,(R Z5481 u103 103),Z2180,Z2180⟩,⟨(R u63 Z3136 63),Z6619,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z593,Z4162,(R (R Z7400 u24 24) u88 88),Z593⟩,⟨Z1411,Z5011,Z1411,Z1411⟩,⟨Z2384,(R (R Z5795 u102 102) u103 103),Z2384,Z2384⟩,⟨(R u127 Z3297 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4478 u102 102),(R (R Z7544 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R Z1550 u86 86),(R (R Z5157 u102 102) u103 103),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2632 113),Z6063,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3534,Z6930,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3542,Z6937,(R u1 Z6 1)⟩,⟨(R u15 Z741 15),Z4492,(R (R (R Z7556 u24 24) u88 88) u122 122),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5163 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6071,Z2647,Z2647⟩⟩,⟨⟨Z175,Z3735,Z7040,Z175⟩,⟨Z978,(R (R Z4735 u72 72) u86 86),Z7689,Z978⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5311 u120 120),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6359 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3980 u72 72),(R (R Z7206 u24 24) u88 88),(R u1 Z420 1)⟩,⟨(R Z1177 u88 88),Z4909,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5491 u120 120),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3153 127),Z6663,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z605,Z4172,(R (R (R Z7410 u24 24) u88 88) u122 122),Z605⟩,⟨(R Z1418 u26 26),(R (R Z5026 u102 102) u120 120),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5801 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,Z6808,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z6962,(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R Z4544 u120 120),Z7588,(R u15 Z766 15)⟩,⟨(R Z1656 u88 88),(R Z5201 u86 86),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2700,Z6122,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3789,(R (R Z7085 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1011,(R Z4773 u72 72),(R Z7729 u122 122),Z1011⟩,⟨(R Z1999 u40 40),(R Z5356 u86 86),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2968,Z6425,Z2968,Z2968⟩⟩,⟨⟨(R Z480 u26 26),(R Z4032 u72 72),Z7230,(R Z480 u26 26)⟩,⟨(R u90 Z1316 90),Z4932,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2252 44),Z5607,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3201,Z6719,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R Z4270 u86 86),(R Z7485 u122 122),(R u79 Z647 79)⟩,⟨Z1437,(R Z5057 u86 86),Z1437,Z1437⟩,⟨(R u113 Z2526 113),(R Z5851 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,Z6846,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z6988,(R u65 Z63 65)⟩,⟨Z864,(R Z4620 u102 102),Z7621,Z864⟩,⟨Z1737,Z5251,Z1737,Z1737⟩,⟨Z2755,(R (R Z6178 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨Z267,Z3830,Z7108,Z267⟩,⟨Z1046,(R Z4807 u72 72),(R Z7767 u122 122),Z1046⟩,⟨Z2133,(R (R Z5390 u86 86) u103 103),Z2133,Z2133⟩,⟨(R u127 Z3056 127),(R Z6490 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z503,(R Z4088 u102 102),Z7270,Z503⟩,⟨Z1343,(R Z4957 u102 102),Z1343,Z1343⟩,⟨Z2327,Z5691,Z2327,Z2327⟩,⟨(R u63 Z3234 63),Z6744,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z690,Z4320,(R (R Z7506 u24 24) u88 88),Z690⟩,⟨Z1494,(R (R Z5079 u86 86) u102 102),Z1494,Z1494⟩,⟨(R u49 Z2543 49),Z5986,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3455,(R Z6883 u122 122),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,Z7010,(R u65 Z118 65)⟩,⟨Z941,(R Z4682 u120 120),Z7650,Z941⟩,⟨(R u100 Z1854 100),(R Z5285 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z6230 u122 122),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,Z7150,(R u79 Z340 79)⟩,⟨Z1093,(R (R Z4870 u72 72) u102 102),(R Z7842 u122 122),Z1093⟩,⟨(R u44 Z2149 44),Z5436,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3106,Z6579,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z555 79),Z4140,(R (R Z7314 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1389,Z4996,Z1389,Z1389⟩,⟨Z2365,Z5736,Z2365,Z2365⟩,⟨Z3264,Z6789,Z3264,Z3264⟩⟩,⟨⟨Z712,(R Z4438 u103 103),(R (R Z7529 u24 24) u88 88),Z712⟩,⟨(R Z1522 u26 26),Z5125,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2594,Z6030,Z2594,Z2594⟩,⟨Z3505,Z6907,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R (R Z6948 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4510,(R (R Z7564 u24 24) u88 88),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5172,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z6090,Z2665,Z2665⟩⟩,⟨⟨(R u100 Z182 100),Z3742,Z7065,(R u100 Z182 100)⟩,⟨Z985,(R (R Z4742 u72 72) u102 102),Z7695,Z985⟩,⟨Z1930,(R Z5320 u86 86),Z1930,Z1930⟩,⟨(R u49 Z2917 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z429,(R Z4000 u72 72),(R (R Z7212 u24 24) u88 88),Z429⟩,⟨Z1235,(R Z4918 u120 120),Z1235,Z1235⟩,⟨(R u44 Z2193 44),Z5498,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3164 127),Z6691,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4186,Z7432,(R Z614 u108 108)⟩,⟨(R u90 Z1424 90),(R Z5034 u103 103),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z5809 u102 102),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3327,Z6814,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z6969,Z35⟩,⟨(R u79 Z790 79),(R (R Z4590 u102 102) u103 103),(R Z7596 u122 122),(R u79 Z790 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5207 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2718 49),Z6138,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R (R Z7091 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1018 u88 88),(R Z4779 u72 72),Z7733,(R Z1018 u88 88)⟩,⟨Z2084,(R (R Z5364 u86 86) u102 102),Z2084,Z2084⟩,⟨(R Z2988 u26 26),Z6437,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4046 u72 72),(R Z7237 u122 122),(R Z484 u26 26)⟩,⟨(R u90 Z1322 90),(R Z4937 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R u44 Z2265 44) u48 48),(R Z5624 u102 102),(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨Z3213,Z6723,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4284 u86 86) u103 103),(R (R Z7490 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1445,(R Z5064 u102 102),Z1445,Z1445⟩,⟨(R u113 Z2530 113),Z5919,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3403,(R Z6855 u122 122),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z6992,(R u65 Z67 65)⟩,⟨(R Z888 u26 26),(R Z4628 u103 103),Z7630,(R Z888 u26 26)⟩,⟨Z1765,Z5261,Z1765,Z1765⟩,⟨Z2768,Z6195,Z2768,Z2768⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3843,Z7118,(R (R Z295 u72 72) u102 102)⟩,⟨Z1069,(R Z4827 u72 72),Z7784,Z1069⟩,⟨(R u44 Z2137 44),(R Z5397 u86 86),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3063 127),Z6523,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4100,Z7287,(R u15 Z518 15)⟩,⟨Z1364,Z4964,Z1364,Z1364⟩,⟨(R Z2342 u111 111),(R (R Z5717 u102 102) u103 103),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3247 63),(R (R Z6750 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,(R Z4340 u103 103),(R (R (R Z7511 u24 24) u88 88) u122 122),Z694⟩,⟨Z1499,(R Z5083 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z5998,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,Z6888,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R Z7015 u122 122),(R u65 Z129 65)⟩,⟨Z952,(R Z4698 u120 120),Z7665,Z952⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5291 u103 103),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2815 63),Z6302,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z364,Z3879,Z7167,Z364⟩,⟨(R Z1097 u24 24),(R (R Z4875 u72 72) u102 102),(R Z7852 u122 122),(R Z1097 u24 24)⟩,⟨Z2153,Z5457,Z2153,Z2153⟩,⟨(R (R Z3120 u108 108) u122 122),Z6590,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z565,Z4148,(R (R (R Z7319 u24 24) u88 88) u122 122),Z565⟩,⟨Z1394,(R Z5003 u102 102),Z1394,Z1394⟩,⟨(R Z2369 u48 48),(R Z5750 u120 120),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3269 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z717,(R Z4458 u120 120),(R (R Z7535 u24 24) u88 88),Z717⟩,⟨(R u90 Z1532 90),Z5136,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2598 49),Z6042,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3522,Z6913,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R (R Z6953 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R Z4520 u102 102),Z7569,(R u79 Z751 79)⟩,⟨(R Z1628 u24 24),Z5177,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2672 u36 36),Z6102,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z194,Z3749,Z7073,Z194⟩,⟨(R Z996 u24 24),(R Z4750 u72 72),(R Z7704 u122 122),(R Z996 u24 24)⟩,⟨Z1934,(R Z5341 u86 86),Z1934,Z1934⟩,⟨(R u49 Z2932 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4014 u72 72) u102 102),Z7218,(R u65 Z441 65)⟩,⟨(R Z1260 u26 26),Z4922,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2230,Z5508,Z2230,Z2230⟩,⟨Z3182,(R Z6706 u122 122),Z3182,Z3182⟩⟩,⟨⟨Z618,(R Z4191 u86 86),Z7438,Z618⟩,⟨Z1429,Z5040,Z1429,Z1429⟩,⟨(R u49 Z2512 49),(R Z5818 u103 103),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3355,Z6818,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z6978,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4598 u102 102),Z7602,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5236,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z6155,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3814,Z7097,Z247⟩,⟨(R Z1022 u88 88),(R (R Z4784 u72 72) u86 86),Z7745,(R Z1022 u88 88)⟩,⟨Z2108,(R Z5372 u86 86),Z2108,Z2108⟩,⟨Z3018,Z6450,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z491 90),(R Z4058 u86 86),Z7249,(R u90 Z491 90)⟩,⟨(R u90 Z1331 90),(R (R Z4943 u86 86) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2295,(R Z5650 u120 120),Z2295,Z2295⟩,⟨Z3223,Z6729,Z3223,Z3223⟩⟩,⟨⟨Z671,(R Z4294 u86 86),(R (R Z7497 u24 24) u88 88),Z671⟩,⟨Z1457,Z5068,Z1457,Z1457⟩,⟨(R u113 Z2534 113),Z5959,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,Z6861,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z6998,(R u65 Z71 65)⟩,⟨(R Z913 u86 86),(R Z4646 u103 103),Z7637,(R Z913 u86 86)⟩,⟨(R Z1789 u36 36),Z5266,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2775,Z6203,Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3849,Z7131,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R (R Z4840 u72 72) u102 102),Z7804,(R Z1074 u86 86)⟩,⟨Z2141,(R Z5402 u86 86),Z2141,Z2141⟩,⟨(R u44 Z3074 44),Z6555,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u15 Z529 15),Z4116,(R Z7292 u122 122),(R u15 Z529 15)⟩,⟨Z1370,(R Z4982 u102 102),Z1370,Z1370⟩,⟨(R Z2347 u111 111),(R (R Z5722 u102 102) u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3252 127),Z6761,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,(R Z4358 u120 120),(R (R Z7519 u24 24) u88 88),Z702⟩,⟨Z1504,Z5095,Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z6014,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,Z6898,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3719,(R Z7026 u122 122),Z152⟩,⟨Z965,Z4708,(R Z7677 u122 122),Z965⟩,⟨Z1874,Z5296,Z1874,Z1874⟩,⟨(R u127 Z2850 127),Z6315,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3883,(R (R Z7188 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨Z1129,(R (R Z4886 u72 72) u120 120),Z1129,Z1129⟩,⟨Z2167,(R (R Z5478 u102 102) u120 120),Z2167,Z2167⟩,⟨Z3124,(R Z6598 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u44 Z583 44),(R Z4156 u102 102),Z7353,(R u44 Z583 44)⟩,⟨Z1402,Z5007,Z1402,Z1402⟩,⟨(R u112 Z2378 112),(R (R Z5790 u102 102) u103 103),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z6797 u24 24) u88 88),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z721,Z4468,(R (R Z7540 u24 24) u88 88),Z721⟩,⟨(R u90 Z1539 90),Z5143,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2621 113),Z6054,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3528,(R (R Z6918 u24 24) u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3586,(R (R (R Z6958 u24 24) u88 88) u122 122),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z4532,Z7582,(R u15 Z760 15)⟩,⟨Z1645,(R Z5195 u86 86),Z1645,Z1645⟩,⟨(R u100 Z2687 100),(R (R Z6114 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3767,Z7079,(R u1 Z211 1)⟩,⟨Z1004,(R (R Z4759 u72 72) u102 102),Z7720,Z1004⟩,⟨Z1944,(R (R Z5349 u86 86) u120 120),Z1944,Z1944⟩,⟨(R u113 Z2956 113),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4022 u72 72),Z7224,(R u65 Z450 65)⟩,⟨(R u90 Z1267 90),(R Z4928 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5599 u102 102),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3197,Z6715,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z631 15),Z4250,Z7445,(R u15 Z631 15)⟩,⟨(R u90 Z1433 90),Z5050,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2521 49),(R Z5837 u103 103),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3378,Z6837,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z6982,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4610 u102 102) u120 120),Z7609,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1733 u36 36),Z5245,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2744 113),Z6163,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z260,Z3826,Z7103,Z260⟩,⟨Z1031,(R (R (R Z4796 u72 72) u86 86) u120 120),(R Z7758 u122 122),Z1031⟩,⟨Z2115,(R (R Z5385 u86 86) u102 102),Z2115,Z2115⟩,⟨(R u127 Z3045 127),Z6470,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z498,Z4076,(R Z7256 u122 122),Z498⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z4951 u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2317,Z5661,Z2317,Z2317⟩,⟨Z3227,Z6735,Z3227,Z3227⟩⟩,⟨⟨Z682,(R Z4306 u86 86),(R (R Z7501 u24 24) u88 88),Z682⟩,⟨Z1471,(R Z5073 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3436,Z6878,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,Z7005,(R u1 Z104 1)⟩,⟨Z926,(R Z4664 u120 120),Z7644,Z926⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5279 u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2801 u86 86) u120 120),Z6222,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,Z7142,(R u15 Z309 15)⟩,⟨Z1083,(R Z4852 u72 72),Z7815,Z1083⟩,⟨Z2145,(R (R Z5409 u86 86) u120 120),Z2145,Z2145⟩,⟨Z3086,(R Z6566 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z544 79),(R Z4126 u86 86),(R (R Z7308 u24 24) u88 88),(R u79 Z544 79)⟩,⟨Z1381,Z4990,Z1381,Z1381⟩,⟨Z2355,(R Z5731 u103 103),Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z6771,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z706,Z4422,(R (R Z7523 u24 24) u88 88),Z706⟩,⟨Z1514,Z5101,Z1514,Z1514⟩,⟨(R u113 Z2573 113),Z6019,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,(R (R Z6903 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3729,Z7034,(R Z164 u36 36)⟩,⟨Z970,(R Z4728 u120 120),Z7685,Z970⟩,⟨Z1894,Z5301,Z1894,Z1894⟩,⟨(R Z2880 u40 40),(R Z6346 u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3911 u86 86),(R (R Z7202 u24 24) u88 88),(R u1 Z408 1)⟩,⟨(R Z1154 u24 24),Z4904,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5485 u103 103) u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3140 63),Z6622,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z594,Z4164,(R (R Z7401 u24 24) u88 88),Z594⟩,⟨Z1412,(R (R Z5021 u102 102) u103 103),Z1412,Z1412⟩,⟨(R u112 Z2386 112),(R Z5796 u102 102),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z6803 u24 24) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4480 u102 102),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u15 Z728 15)⟩,⟨Z1553,(R Z5158 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2633 113),Z6066,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,(R (R Z6932 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36832 ok36832)
