import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s9142 : Store4 := (node (node (node (node (node (lf 155659) (lf 3178821) (lf 828755793951522858) (lf 155659)) (node (lf 126456052433063) (lf 105557948629020) (lf 126456052433063) (lf 126456052433063)) (node (lf 11953940561512800755778) (lf 122606955347988) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642281) (lf 5906235400) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 42334217805837) (lf 3309941) (lf 101162049634360) (lf 42334217805837)) (node (lf 12953444497) (lf 589864) (lf 12953444497) (lf 12953444497)) (node (lf 44535120437257) (lf 122609103208522) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040714415) (lf 91266444738572) (lf 16040714415) (lf 16040714415))) (node (node (lf 48929945329673) (lf 1080943082922901520) (lf 6980042820) (lf 48929945329673)) (node (lf 31339772715033) (lf 837769591081353270) (lf 31339772715033) (lf 31339772715033)) (node (lf 1071978770998050958) (lf 97859890479112) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781943) (lf 91266444738580) (lf 16577781943) (lf 16577781943))) (node (node (lf 1826967) (lf 105563317338136) (lf 1826967) (lf 1826967)) (node (lf 104466155389082) (lf 737356) (lf 104466155389082) (lf 104466155389082)) (node (lf 1827023) (lf 101159096745992) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 5369266196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666164743) (lf 3342661) (lf 93465468239914) (lf 22541666164743)) (node (lf 57728185999369) (lf 1117024657037197340) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023109831) (lf 14965932052) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807456308923179341512744) (lf 93461307097100) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892722831) (lf 3187075) (lf 6979878972) (lf 13892722831)) (node (lf 12886327440) (lf 16643981352) (lf 12886327440) (lf 12886327440)) (node (lf 57730333810761) (lf 14966227048) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852679219) (lf 4563894284) (lf 7852679219) (lf 7852679219))) (node (node (lf 12349284502) (lf 1116976278524887064) (lf 6980042832) (lf 12349284502)) (node (lf 66524816023593) (lf 136351656640566) (lf 66524816023593) (lf 66524816023593)) (node (lf 44535388905489) (lf 7784792072) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528306077753) (lf 93464394285076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953329817) (lf 117657945423896) (lf 12953329817) (lf 12953329817)) (node (lf 35738221912093) (lf 136353804124246) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 4563894280) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 111058459639828) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40134926082057) (lf 3195211) (lf 101159633649720) (lf 40134926082057)) (node (lf 15704899755) (lf 131948911886376) (lf 15704899755) (lf 15704899755)) (node (lf 44535120453701) (lf 105014501015590) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925291) (lf 4563566604) (lf 1925291) (lf 1925291))) (node (node (lf 10738606222) (lf 79169669267472) (lf 7785349180) (lf 10738606222)) (node (lf 11289920815357025861650) (lf 5100863532) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 99740291179273090748661770) (lf 97859890413576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 204517015437412) (lf 6979813388) (lf 204517015437412) (lf 204517015437412))) (node (node (lf 86441664369572614215221262) (lf 864774695634173976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16711622839) (lf 1080966172667084858) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 828755793682972680) (lf 66526426882121) (lf 66526426882121)) (node (lf 2040054) (lf 97863514603540) (lf 2040054) (lf 2040054))) (node (node (lf 417827) (lf 4832165916) (lf 417827) (lf 417827)) (node (lf 1564855) (lf 14965440524) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 7785119752) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 7785480212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 5033517067) (lf 3211625) (lf 101160975827000) (lf 5033517067)) (node (lf 1433647) (lf 105557948629032) (lf 1433647) (lf 1433647)) (node (lf 44535120453641) (lf 6375997500) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194319) (lf 828753594659684364) (lf 16175194319) (lf 16175194319))) (node (node (lf 151734483853330) (lf 819734301850910736) (lf 108858631045188) (lf 151734483853330)) (node (lf 9076653869361651826838) (lf 16643981356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 44535388921869) (lf 5368807432) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712130791) (lf 6979977228) (lf 16712130791) (lf 16712130791))) (node (node (lf 1564833) (lf 1116976278525018136) (lf 1564833) (lf 1564833)) (node (lf 1116998273120780440) (lf 136347495530568) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778331) (lf 93465468026888) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 5906071572) (lf 2023615) (lf 2023615))) (node (node (lf 12215238823) (lf 105557411594268) (lf 12215238823) (lf 12215238823)) (node (lf 106115624272032) (lf 14966128652) (lf 106115624272032) (lf 106115624272032)) (node (lf 16577781959) (lf 6979878920) (lf 16577781959) (lf 16577781959)) (node (lf 3506477) (lf 909818389160558630) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 9518817198302440800262) (lf 3195205) (lf 828755795830571050) (lf 9518817198302440800262)) (node (lf 31338833174537) (lf 5100863516) (lf 31338833174537) (lf 31338833174537)) (node (lf 1459221259681833026) (lf 14965833748) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 62129453998121) (lf 6979977224) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887797112474236461066) (lf 3424633) (lf 101160975990840) (lf 9887797112474236461066)) (node (lf 16174817455) (lf 136347495497768) (lf 16174817455) (lf 16174817455)) (node (lf 57730333745221) (lf 122609103339594) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974385) (lf 97860561813516) (lf 1974385) (lf 1974385))) (node (node (lf 48932092846101) (lf 1116971880478736400) (lf 108858631127110) (lf 48932092846101)) (node (lf 66524279136297) (lf 864791188845625398) (lf 66524279136297) (lf 66524279136297)) (node (lf 1071978770998018190) (lf 4563566600) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577650871) (lf 91267250044948) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564815) (lf 83567984574488) (lf 1564815) (lf 1564815)) (node (lf 35738222026797) (lf 1117024657037197388) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925351) (lf 101159633616904) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 6979878932) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 93465468338218) (lf 22541666230281)) (node (lf 1333122668064743462) (lf 105557411594280) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14362984647) (lf 860280998456541222) (lf 14362984647) (lf 14362984647)) (node (lf 7181262891) (lf 97859890479116) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892968591) (lf 684626311150501904) (lf 6979977276) (lf 13892968591)) (node (lf 16107700398) (lf 102259413696556) (lf 16107700398) (lf 16107700398)) (node (lf 48933703852041) (lf 1342275592) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023667) (lf 108856349261836) (lf 2023667) (lf 2023667))) (node (node (lf 12349341849) (lf 83565836828696) (lf 12349341849) (lf 12349341849)) (node (lf 66524816023577) (lf 864793387868880954) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990871) (lf 91265370996744) (lf 1990871) (lf 1990871)) (node (lf 66528305946681) (lf 93465468026900) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12953329809) (lf 131951596797976) (lf 12953329809) (lf 12953329809)) (node (lf 516155) (lf 14965374984) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 5369200648) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 5906235412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205152083120300038) (lf 3318163) (lf 891813885987225656) (lf 9740205152083120300038)) (node (lf 15704998059) (lf 136347495268392) (lf 15704998059) (lf 15704998059)) (node (lf 57729259987013) (lf 105014501474342) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974507) (lf 5905743884) (lf 1974507) (lf 1974507))) (node (node (lf 3422724115) (lf 79167790317584) (lf 7785480252) (lf 3422724115)) (node (lf 12550856883) (lf 589868) (lf 12550856883) (lf 12550856883)) (node (lf 15705161931) (lf 101158827950088) (lf 15705161931) (lf 15705161931)) (node (lf 204517216788580) (lf 7785119756) (lf 204517216788580) (lf 204517216788580))) (node (node (lf 1319067) (lf 83567715909656) (lf 1319067) (lf 1319067)) (node (lf 12953526425) (lf 1116998268757803072) (lf 12953526425) (lf 12953526425)) (node (lf 48934106505241) (lf 93463052107784) (lf 48934106505241) (lf 48934106505241)) (node (lf 2039992) (lf 101159096746004) (lf 2039992) (lf 2039992))) (node (node (lf 1368103) (lf 131948911853596) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 105014500835340) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 108856349327368) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 6789167522324991524902) (lf 3309863) (lf 3309863)))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 101162049568824) (lf 24740957921293)) (node (lf 11745452199) (lf 12885426216) (lf 11745452199) (lf 11745452199)) (node (lf 57729259986953) (lf 14965997628) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194287) (lf 91263491948556) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429905047) (lf 837748700360425488) (lf 111057654333508) (lf 14429905047)) (node (lf 1515577) (lf 1117024657037197356) (lf 1515577) (lf 1515577)) (node (lf 42336231399437) (lf 5905678344) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880279) (lf 6980042764) (lf 16577880279) (lf 16577880279))) (node (node (lf 1826977) (lf 100065759117336) (lf 1826977) (lf 1826977)) (node (lf 33539064487979) (lf 14362001480) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 93466273333256) (lf 778327) (lf 778327)) (node (lf 135255903944894) (lf 6979813396) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 126456052433063) (lf 4832198684) (lf 126456052433063) (lf 126456052433063)) (node (lf 565315) (lf 14966226956) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 108857020432392) (lf 16577781927) (lf 16577781927)) (node (lf 3162419) (lf 91264834371622) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 2617319431) (lf 3260741) (lf 828755796904312874) (lf 2617319431)) (node (lf 57728185999399) (lf 131948912115740) (lf 57728185999399) (lf 57728185999399)) (node (lf 1459221259950268482) (lf 122608834625556) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 66527500509225) (lf 7785283592) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9887797121270329483274) (lf 3449251) (lf 101162049798200) (lf 9887797121270329483274)) (node (lf 16174669969) (lf 131948912148520) (lf 16174669969) (lf 16174669969)) (node (lf 48933166948361) (lf 14965997648) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657395039200723048) (lf 101160975794188) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 48932092846089) (lf 9664413712) (lf 108858631192646) (lf 48932092846089)) (node (lf 66524279136281) (lf 100060658991158) (lf 66524279136281) (lf 66524279136281)) (node (lf 8781650092016033906830) (lf 5368872968) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2039929) (lf 828755793682972692) (lf 2039929) (lf 2039929))) (node (node (lf 2214830097) (lf 10201137176) (lf 2214830097) (lf 2214830097)) (node (lf 35738222026781) (lf 13825163342) (lf 35738222026781) (lf 35738222026781)) (node (lf 16242262246) (lf 101160975794184) (lf 16242262246) (lf 16242262246)) (node (lf 3285391) (lf 7785185300) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 93465468403754) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 4832198696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15436726471) (lf 860285396503117862) (lf 15436726471) (lf 15436726471)) (node (lf 1958123) (lf 101158828015628) (lf 1958123) (lf 1958123))) (node (node (lf 44531361898505) (lf 684626313029550096) (lf 7785283644) (lf 44531361898505)) (node (lf 16107552912) (lf 105557948629036) (lf 16107552912) (lf 16107552912)) (node (lf 57729796874249) (lf 91262015340552) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990835) (lf 111055640952844) (lf 1990835) (lf 1990835))) (node (node (lf 3959660571) (lf 83567715876888) (lf 3959660571) (lf 3959660571)) (node (lf 66524279021593) (lf 102259682246714) (lf 66524279021593) (lf 66524279021593)) (node (lf 1982678) (lf 91266444738568) (lf 1982678) (lf 1982678)) (node (lf 66527500640313) (lf 93466273333268) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 319523) (lf 136349643374616) (lf 319523) (lf 319523)) (node (lf 1581247) (lf 14965833736) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 5906071560) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 6979977236) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885787659) (lf 3514795) (lf 909828284765143096) (lf 2885787659)) (node (lf 33538124898317) (lf 100060390408232) (lf 33538124898317) (lf 33538124898317)) (node (lf 40136939708425) (lf 122607492726834) (lf 40136939708425) (lf 40136939708425)) (node (lf 1966314) (lf 6979485708) (lf 1966314) (lf 1966314))) (node (node (lf 15944596496403) (lf 79169669365776) (lf 108857020432452) (lf 15944596496403)) (node (lf 1515699) (lf 131948912115756) (lf 1515699) (lf 1515699)) (node (lf 1917131) (lf 4026630152) (lf 1917131) (lf 1917131)) (node (lf 8121147447) (lf 6979878924) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319063) (lf 10200907800) (lf 1319063) (lf 1319063)) (node (lf 16711688377) (lf 136352327729216) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882073) (lf 93463857414152) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023663) (lf 101160975794196) (lf 2023663) (lf 2023663))) (node (node (lf 30239724216359) (lf 136347495235612) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 14965833740) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 5369266184) (lf 16040911047) (lf 16040911047)) (node (lf 3522857) (lf 828753594928267302) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42333143965709) (lf 3441009) (lf 101162854875192) (lf 42333143965709)) (node (lf 11745419407) (lf 5100863528) (lf 11745419407) (lf 11745419407)) (node (lf 48933703852101) (lf 14965997636) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943823) (lf 91264028819468) (lf 16040943823) (lf 16040943823))) (node (node (lf 13745439023113) (lf 79169938063376) (lf 5906235460) (lf 13745439023113)) (node (lf 35737953558569) (lf 837765193034842158) (lf 35737953558569) (lf 35737953558569)) (node (lf 44535388872717) (lf 6979420168) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880247) (lf 7785480204) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269903) (lf 837753098406936600) (lf 1269903) (lf 1269903)) (node (lf 104466155454634) (lf 737352) (lf 104466155454634) (lf 104466155454634)) (node (lf 778319) (lf 97860561813512) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 7785119764) (lf 8658034801) (lf 8658034801))) (node (node (lf 15436464295) (lf 360476) (lf 15436464295) (lf 15436464295)) (node (lf 581699) (lf 105014500835348) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 108857557303304) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 909818389563260966) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 4765048839) (lf 3293509) (lf 93463857627178) (lf 4765048839)) (node (lf 57727112241161) (lf 136347495497756) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217785703672605851654) (lf 122609103093780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820872) (lf 6980042760) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11745239183) (lf 3539321) (lf 5369266236) (lf 11745239183)) (node (lf 16174817425) (lf 136347495530536) (lf 16174817425) (lf 16174817425)) (node (lf 57729259970569) (lf 14966128720) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974511) (lf 101162049536012) (lf 1974511) (lf 1974511))) (node (node (lf 10738671766) (lf 83567715778584) (lf 111057654382666) (lf 10738671766)) (node (lf 35737953443865) (lf 1116992771199664182) (lf 35737953443865) (lf 35737953443865)) (node (lf 62127843434573) (lf 6979485704) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528306077785) (lf 93463052107796) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10805780625) (lf 1116976278525247512) (lf 10805780625) (lf 10805780625)) (node (lf 33539064438813) (lf 14362034262) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852597349) (lf 101162049536008) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 111057654333460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926016521) (lf 3162443) (lf 93466273841194) (lf 40134926016521)) (node (lf 128655344124075) (lf 360488) (lf 128655344124075) (lf 128655344124075)) (node (lf 15436792007) (lf 860288695038050342) (lf 15436792007) (lf 15436792007)) (node (lf 1925323) (lf 4026695692) (lf 1925323) (lf 1925323))) (node (node (lf 44531361882121) (lf 9150269686876188377104) (lf 6980042812) (lf 44531361882121)) (node (lf 16107700368) (lf 1116998268757737516) (lf 16107700368) (lf 16107700368)) (node (lf 57730333745161) (lf 93461307031560) (lf 57730333745161) (lf 57730333745161)) (node (lf 1675405039932162148) (lf 5369200652) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 33537050976269) (lf 10200875032) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526455) (lf 927843783054786618) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 801734195516096520) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445145505848) (lf 909824986230177812) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 352291) (lf 2953117724) (lf 352291) (lf 352291)) (node (lf 1564859) (lf 14965997576) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 6979813384) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 7785283604) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 101160438956088) (lf 5033271307)) (node (lf 164930771066892) (lf 102259413696552) (lf 164930771066892) (lf 164930771066892)) (node (lf 57729796874311) (lf 14965833788) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584211023) (lf 7784792076) (lf 7584211023) (lf 7584211023))) (node (node (lf 151734215417874) (lf 79169669398544) (lf 108857557303364) (lf 151734215417874)) (node (lf 135802102669479) (lf 136347495497772) (lf 135802102669479) (lf 135802102669479)) (node (lf 44535388921925) (lf 4563501064) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130803) (lf 111057654333452) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319055) (lf 1080947480969183256) (lf 1319055) (lf 1319055)) (node (lf 16711622809) (lf 131948912148552) (lf 16711622809) (lf 16711622809)) (node (lf 66526426767385) (lf 93464394285064) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023647) (lf 4563894292) (lf 2023647) (lf 2023647))) (node (node (lf 88859811084653856798556166) (lf 100059182366748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953526433) (lf 14965997580) (lf 12953526433) (lf 12953526433)) (node (lf 16040911015) (lf 5906137096) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 828753596807315494) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42334217707533) (lf 3277173) (lf 101160975892536) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 113254932742184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 57729796874309) (lf 14966128708) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911055) (lf 91264834125836) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759285257) (lf 927820693310603280) (lf 6979977284) (lf 31337759285257)) (node (lf 66524816023607) (lf 95662612480046) (lf 66524816023607) (lf 66524816023607)) (node (lf 44535523139655) (lf 7784726536) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781975) (lf 891803990382395412) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237135) (lf 864774696171208728) (lf 1237135) (lf 1237135)) (node (lf 104466155454618) (lf 16643981384) (lf 104466155454618) (lf 104466155454618)) (node (lf 1827031) (lf 97861903990792) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 111055641018388) (lf 3162371) (lf 3162371))) (node (node (lf 15436529831) (lf 102259413696540) (lf 15436529831) (lf 15436529831)) (node (lf 614467) (lf 122606686879764) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 108858631045128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 91266445148198) (lf 3547567) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p9142 : Prog := (q (q (ReplayFast.packedGroup 6 0x11408c414b8296056421981cb085d05660e481cd08610536010801f0461052e20e841b038e1062029c17b00a5046601f83d880bf0d8402f8418801b05a40d7800c820b0eb41d5813f075d0206030808081670dc4017842c802302cc00840fd824e03fa06fc03903da040a00bc01701bd03be00b81188163005c0774061802e05da02dc01703b5011e00b81ab029900de0b58036802f02c4082806100b6011c0b18017062e0c74176804f029601041234017802e018402d804703ae07440af8150802f04140b4816302c204cc058831b05de0c8402781270276005c080820903d203f4011414b82460c7409782ec829305fc0c182748023033c008414581aa077a07dc0bf028205f206fc17502f1000e07d8003001900a601483188023004406f4143814e0362081c16b020501de017821880a702dc03f401180a603e2007c02b0289003609e81008003036c00080768017002c0068233002208aa006c00f001a092a005c28d046e002c129401d803a08da084c15f0331027604e807c805305740ac82e505ba00a40a4815902b60b9c0a1815d05ca042410781ef02b2056c0a582e6829305640ad82e702ba0624172414382b20b740ae82e502b60b9c0a481430313052c0c4414982b205741728029805209140a482e083df063c0b24135831e04d208cc1a703b5022e03a8119011607bc113401d803e00720bec17d0219080e138800b048d070e14b81b9801609720d5c1ab03b506de0dc81b702c9023604681d1036e08920bcc17903b500ee0e1803a817f05f403e40bd817e02f406180c9058502f616380bd05a5055e0ab82a080cf019c02341ff819209b20fec1a70319051e16782cd028e0b4205fc299054602fc14a41f185320a8c065824c83d70cf4042832c83cf0a2c12580cb052507962118365025a10920f0c36107ea021c20d41df80d603e2002c087000906ce1fb8425010e0d920abc24f02ae0aa20d6c18503060b8a0d2c3e302420d1a08dc11b06a60d6408f83548237046c09681a481d303a41b78369023e0daa074c0e9025a049c21340e98852048421540e581c60a0415680e70595038e07180e901ca0aaa071c27b01c609fa0d2c1210811045e08b81a480bf01041e9405580aa017c018419d87020674211419f870210f40938448833b00fc1f54113822605420c6c18d032906260cf819c82e705fc0c28290803b007413d411b8816049c20340b98492046a01dc03b0171053e0b8806d03e2062208dc38706fa0dda08cc1b5039d045e111821c8027081c0854005824e00140368173002501c60d480fe806706a4019807081df03bc0ed411581f6085a083c029020d042e0b4810a8227070c0a741118232044408a811b0225044608c811106ea045c1bc4119835a045408c8112835b04441b94119822a04b421a4113822610fa08ac121024e04542214113825a046421c411182220e0c089837a8223047c088837e833b06740b241738896079a0b1c1b305e902c617881eb0161001e09f80068217049c080406d82e20014043806c8127064404940b1820a0c1c00b810b060605a409d8113020208040f0820b061204fc00380b105fe062c04d830082170c140af8161021503f60178324800f001c0b980fc820b0c7c08281eb03ca0c8a082c31f065205ac082820503be057c0d68163062907d609d810483cb04dc19341b385ee0be40f28169020608140ef82fb038e06ca0f5c1610265079609382ea835f06bc0c4405d80a601720c3c1910329026e04d80908267063c0994001800201c20b1c1a902d606c20a9c1e5040903c610680b080f3054c07880f300f105560b18194804b0054012415385e60c440a98155061e03c407682fd009e09dc13c80bd04dd054e04a815282ab02d41888313061a0bf4179804f035200cc01c81eb00c601c406d8153861603bc079818682a3054c136826502a209a20a9c15302aa0ba20f1c2b90566055c12a4091832202420a7c03b029d06be0f18202833306ec0ed41878322023a02ec05d0061000e00182008263080c0f18187034602ba083c199028503fe0b581ae811b06e40e8407780de0232036c06d00ed02c607f813080e301c405840fd81fa041a0f7c1ff03e9014610a805083d307f40f441df8436087a001c229000501460f780508007077c00140dd81de0372034c0d300d106b60d6814c813f03cc04f414382c2050a05cc0f10171053e0af814e81f303b407c41af835e040c110c207044100de0198036844b064c0b2410381f6040a111c22504450ac61b7833d009e0d1a141c063040100de07d803703da040a06fc0ef01bd05de0bd817703b501a6076806901f1038607780e0847b08f4141801b056109261248441023610da124c127022a11120aac15705b5054e0aa815305bd08be124822f0036096210cc219008a01041c64219874a00fc1c94217824e05a4081421386a20f140208402840f084c10341ed841207f40f6421182fa01fa0fdc1eb00c708a40fd404b805200c2024c04900aa012a02cc05900c600c20a0c1610056050201cc0330071040607d8100820b03ec08241e583ca087c0d841f1842207c20a0c1a1028105160b081a10289083e0b08140841708a410741e183c2082a108c229042d07de11481f6841b083410841e383c60862106c1e30419112e11481f086fb044c093812306f9) (ReplayFast.packedGroup 6 0x1600c800f000e00240c680ab000a009c029805a8013001c0ca818f016a003c06e8001015a02bc0a080f501aa033c069800b007d001e00780b5000e0374006801301c6007c072803f01a6039c004401387520ecc1d180130761004601a8102801702ec00580eb0012039c0268011045a090411a8243047208fc02081b5032e0052008c0290036019401183a90746025c1d7803703f200b401e80508013080c1184001816a0044007800907b60e541e883cb004202541f3818b000208041f1816b03e9002600b81c5002202d4004834103520d0c00e80fe8013005c00880b500120e2c0d481c5002203f41c8400b838608ea004c01102ce005c00780d501ae03440e28021004a02a404c8009003a00ac057800b034602340178031027604c4080403182da05bc03f810d077d00be1eb8095078d00ae00381fd004e055403f40218042005a012c0b5002e00440e283df079e049c0384021831e043a00bc0b5001e007405580dd0042001c0fe805b002e009c002c0f700960012010c00d06560e3c1c5838901b6007e11d80e5052e034c0dc401382d206a4009401d803e069400f812d005d00060fb806303520002009c1b104420452002c03b014201ac0038155006202d4099809d021a035406780dd02220074009800500560084021802501ce0b040a382bd00ea01e2021c297053e039c082403b800e061a00ec00701420afc14e80ed03be007413182d7028a033c04082d900e60b1407881dd01160d3402083c0805f0d1c08f834280230e5c1f8834907de00bc01d83e5021608240f483dd001e00441e6403b87ca00ec09d8195031e0fa201dc349000e00ec1f883ef010e04b41e1809b072e0f741e6802f012a08da01dc39706920fbc1f88007007500fe00580690559005e00e80b7002e028406c403b825a011200bc0170075003e04881910126061c079819b0162003c023403b816e01ea015c0a504e20a1c0c08284800b00ac05e8173000900d60b5815280570a4c0b9828c804b0ec419a80870735004e05380c7002500560c08014804702cc1d9401f87c20fb40938344803301dc00c801f024604bc1ba401f803210fc0928382803b01540334019825604740948378802b077408b8160802710ec09c83b4801f07540ec805c80130024108800e80230254012400d847a053400e400583060aea001c04903a6000c0098005001a016400f400d802a00140098003001a007c00c8023070e002c05080108047060c05e401f86ca109420f81270179006612b80cd0575004e0e98005000e000c009805900160d9200ac003051d004e00280070006028c0058365051e0034008c0bf0172094c06682b6800b074c0f1800383a600ec03b8003013600ec064813f000a0224126813f00260322002c3bb085e02542064003807601dc00a803b00060014006801103fa077c013401180320644050808f0022010a00ac003015a02bc07c8057030e063404f401382b6046401f8095079100161b28425074a0fdc20f8005013202b40ef80a8800b01b400281f3003e004a006c1b300c203041a54009834200aa001c1d3000e00ec006809b00ee000c00c80a3002e01f2001c07706ca10941d2841f07aa100c211805f02d204f4080806f002a00bc104822d03d2002401180350005003601d800d00ef067c03b8387023e0dda03bc12d02421102030c08501060e1a006c00700c2068c03b838707020ddc19d834b02e20214006407780c20304126823500ee0672060c08901060ffa030c36507ee1094043805e8087010c126405f86ca079421183a5008b00bc11a402b8056027a021c295018a0a8a01dc0ab0076074c09a80fb0226057a01dc1d30086001c0ab8151008a00ec02f8061019a03041644061845e030c12d405f83a6055c02281510156010c030805f012a0782030c1a703220172022c04503d6022404183a0804f02a40578027013d017e2028351010e0fca022c3a70666021c1cc404383a6038402f8061008609b4061825b0022024c13581810396103c1de80950295010e066804500860d0c1a3812305bd017e02f80cb04c9017e0ad818700be084a070c1d302ad017e04a805e815703b405540cb819604bc092842081970d9c091836281930cec1b6809506ad02ae07980a98152001c05540c7827a04da05ec28d056e060415a407380e606b4152817f054d029e21f844702760ee203cc079073e04ec1fe405b83fa016a052c149051206141394073853a0b640c082d6803300640f8401780e6005a045c0c301150236043814e80f30fec1fc81390739016602c81e680c301840ae80c7019a0b52030c29b0552032c127405d8212016a02cc059055e031c12c405981920334128401780f20182003c1a7014a029c048805d00b2038400380e5002e0442003c19300b2029404880a7034e03a40778159002e041c099808d036e057c05e8413082a0fd420b8411000e1002077c05901dd023602a8067011a064c02c81630285006600c825f0192099a0b1c15901dd04fe20c83a5012a100a09bc137076d03c614e8163057d006606680c705a5001e09b818b003204fc078800682c701d4162415d83fe09820adc15d02b505860ee81ce821f06dc0e8401780b6005c08781bb0449057e030807e821304240df816482bb086419580430675056e10c833282b307040de81648233)) (q (ReplayFast.packedGroup 2 0x3c005800700120034008809504f9004619b8331067a0cfc08f80de801b0d4c08d835b01be0d3a004c0e90011002e05a8001000a003c158800b009e0cdc19c8331065e0cfc08f80db02060a0c019400b86e20d740d4837106d203a4008400986e20da406f835c800f0d7c1c2836b06aa036c01c81fb0065) (ReplayFast.packedGroup 0 0xc0028001016a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9142 : (runProg 5 (evenMask 217) (s9142,get4 s9142 0) p9142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h48 h82 h84 h86 h88 h104 h106 h108 h116 h118 h126
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u122 := (R u126 (R u106 (R u90 Z3010 90) 106) 126)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u100 := (R (R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108) u116 116)
  have u105 := (R (R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108) u122 122)
  have u110 := (R (R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108) u122 122)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have u125 := (R u126 (R u118 (R u110 Z3211 110) 118) 126)
  have u128 := (R u126 (R u118 (R u110 Z3217 110) 118) 126)
  have u94 := (R u126 (R u118 (R u110 Z3223 110) 118) 126)
  have good : Claims4 f s9142 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R Z7423 u94 94),(R u1 Z12 1)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z5138 u78 78) u100 100),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R Z1733 u42 42),(R Z6112 u74 74),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2665,(R (R (R Z6864 u68 68) u104 104) u108 108),Z2665,Z2665⟩⟩,⟨⟨Z267,Z3848,(R (R Z7649 u98 98) u116 116),Z267⟩,⟨(R u88 Z1216 88),(R (R (R (R Z5273 u48 48) u84 84) u100 100) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1831,(R Z6612 u108 108),Z1831,Z1831⟩,⟨(R u127 Z2852 127),(R (R Z6929 u70 70) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z580,(R Z4865 u100 100),(R (R (R Z7760 u98 98) u108 108) u116 116),Z580⟩,⟨Z1402,(R Z5588 u100 100),Z1402,Z1402⟩,⟨(R Z2027 u104 104),(R (R Z6735 u68 68) u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3062 127),(R (R Z7065 u74 74) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5008 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R (R Z5807 u48 48) u102 102) u109 109) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6818 u68 68) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R (R (R Z7130 u74 74) u98 98) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z149,Z3641,(R (R Z7450 u98 98) u116 116),Z149⟩,⟨Z990,(R Z5190 u78 78),Z990,Z990⟩,⟨Z1808,(R (R Z6144 u74 74) u104 104),Z1808,Z1808⟩,⟨Z2670,(R (R Z6886 u70 70) u74 74),Z2670,Z2670⟩⟩,⟨⟨(R u79 Z335 79),Z3866,(R (R (R Z7694 u94 94) u98 98) u116 116),(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5308 u48 48) u84 84) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1835,(R (R Z6708 u116 116) u122 122),Z1835,Z1835⟩,⟨(R u49 Z2921 49),(R (R (R Z6982 u70 70) u94 94) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R Z4919 u78 78),(R (R (R Z7824 u104 104) u108 108) u116 116),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨Z1412,(R (R Z5648 u48 48) u112 112),Z1412,Z1412⟩,⟨Z2043,(R (R (R Z6747 u68 68) u74 74) u122 122),Z2043,Z2043⟩,⟨Z3086,(R (R Z7077 u74 74) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z790 79),(R (R Z5043 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1514,(R (R Z5858 u48 48) u112 112),Z1514,Z1514⟩,⟨(R u49 Z2544 49),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R (R Z7151 u74 74) u122 122),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z161,Z3663,(R (R Z7633 u94 94) u98 98),Z161⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R Z5205 u84 84) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1819,(R Z6250 u94 94),Z1819,Z1819⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R (R Z6891 u70 70) u74 74) u98 98),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R (R Z4758 u78 78) u100 100),(R (R (R Z7726 u94 94) u108 108) u122 122),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R Z1260 u26 26),(R (R (R Z5373 u86 86) u100 100) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z1894,(R (R Z6718 u68 68) u70 70),Z1894,Z1894⟩,⟨(R (R (R Z2990 u26 26) u42 42) u62 62),(R (R (R Z6989 u70 70) u94 94) u116 116),(R (R (R Z2990 u26 26) u42 42) u62 62),(R (R (R Z2990 u26 26) u42 42) u62 62)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4941 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u90 Z1424 90),(R Z5669 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2250,(R Z6781 u68 68),Z2250,Z2250⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z7104 u74 74) u116 116),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5063 u78 78) u84 84) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6032 u70 70) u74 74),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R (R (R Z6838 u68 68) u94 94) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R (R (R Z7171 u74 74) u116 116) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3794,(R (R Z7638 u94 94) u108 108),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z5258 u84 84) u100 100),Z1129,Z1129⟩,⟨Z1825,(R (R Z6507 u94 94) u104 104),Z1825,Z1825⟩,⟨(R u127 Z2840 127),(R Z6920 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),(R Z4828 u100 100),(R (R Z7738 u98 98) u116 116),(R (R (R Z484 u2 2) u26 26) u42 42)⟩,⟨Z1392,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1392,Z1392⟩,⟨Z1928,(R (R (R Z6724 u68 68) u70 70) u104 104),Z1928,Z1928⟩,⟨(R u127 Z3049 127),(R (R (R Z7019 u70 70) u104 104) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4950 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1445 u84 84),(R (R Z5759 u100 100) u102 102),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6790 u68 68) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R (R (R Z7123 u74 74) u94 94) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R Z5077 u78 78) u86 86),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6092 u70 70) u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u113 Z2634 113),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3533,(R Z7354 u98 98),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3633,(R Z7429 u108 108),(R (R u1 Z18 1) u2 2)⟩,⟨Z978,(R (R (R Z5148 u78 78) u100 100) u102 102),Z978,Z978⟩,⟨(R (R Z1736 u2 2) u42 42),(R (R Z6132 u74 74) u98 98),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨Z2666,(R (R (R Z6866 u68 68) u104 104) u116 116),Z2666,Z2666⟩⟩,⟨⟨(R Z269 u2 2),Z3860,(R (R Z7668 u104 104) u108 108),(R Z269 u2 2)⟩,⟨(R u88 Z1217 88),(R (R Z5275 u84 84) u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1832,(R Z6620 u116 116),Z1832,Z1832⟩,⟨Z2859,(R (R Z6960 u70 70) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z581,(R Z4866 u100 100),(R (R Z7779 u104 104) u116 116),Z581⟩,⟨Z1403,(R Z5598 u100 100),Z1403,Z1403⟩,⟨(R Z2028 u104 104),(R (R (R Z6738 u68 68) u74 74) u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3063 127),(R (R Z7067 u74 74) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5012 u100 100) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1502,(R Z5814 u102 102),Z1502,Z1502⟩,⟨(R u113 Z2530 113),(R (R Z6819 u68 68) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R (R (R Z7134 u74 74) u98 98) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z158,Z3642,(R (R Z7471 u104 104) u116 116),Z158⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5197 u84 84) u86 86),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z6234,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z6888 u70 70) u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4735 u86 86),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u79 Z346 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5353 u86 86) u100 100),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1836,(R (R (R Z6713 u68 68) u70 70) u74 74),Z1836,Z1836⟩,⟨(R u113 (R u105 Z2952 105) 113),(R (R Z6983 u70 70) u94 94),(R u113 (R u105 Z2952 105) 113),(R u113 (R u105 Z2952 105) 113)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R (R Z4921 u84 84) u86 86),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨Z1413,(R Z5653 u100 100),Z1413,Z1413⟩,⟨(R u106 (R u105 Z2112 105) 106),(R (R Z6774 u68 68) u108 108),(R u106 (R u105 Z2112 105) 106),(R u106 (R u105 Z2112 105) 106)⟩,⟨Z3087,(R (R Z7079 u74 74) u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5051 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5956 u68 68) u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R (R (R Z6832 u68 68) u94 94) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,(R (R (R Z7153 u74 74) u104 104) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3756,(R Z7634 u94 94),(R Z164 u2 2)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R Z5206 u84 84) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨Z1821,(R Z6290 u122 122),Z1821,Z1821⟩,⟨(R u126 (R u118 Z2781 118) 126),(R (R (R Z6896 u70 70) u74 74) u108 108),(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4768 u84 84) u86 86),(R (R (R Z7731 u94 94) u116 116) u122 122),(R u1 Z414 1)⟩,⟨(R u90 Z1262 90),(R (R (R (R Z5378 u48 48) u86 86) u100 100) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u102 102),(R (R Z6719 u68 68) u70 70),(R (R (R Z1920 u69 69) u97 97) u102 102),(R (R (R Z1920 u69 69) u97 97) u102 102)⟩,⟨(R (R (R Z2991 u26 26) u42 42) u62 62),(R (R (R Z6991 u70 70) u94 94) u122 122),(R (R (R Z2991 u26 26) u42 42) u62 62),(R (R (R Z2991 u26 26) u42 42) u62 62)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4942 u86 86) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u90 Z1432 90),(R Z5715 u100 100),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2251,(R (R Z6783 u68 68) u98 98),Z2251,Z2251⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R Z7107 u74 74) u94 94),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z917,(R (R Z5070 u78 78) u84 84),Z917,Z917⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6038 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z6839 u68 68) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z7295,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z261,Z3823,(R (R Z7640 u94 94) u116 116),Z261⟩,⟨(R u88 Z1156 88),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1828,(R (R Z6516 u94 94) u108 108),Z1828,Z1828⟩,⟨(R u127 Z2841 127),(R (R Z6921 u70 70) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4839 u100 100),(R (R Z7745 u98 98) u116 116),(R u79 Z557 79)⟩,⟨Z1394,(R Z5415 u86 86),Z1394,Z1394⟩,⟨Z1931,(R (R (R Z6726 u68 68) u70 70) u108 108),Z1931,Z1931⟩,⟨(R u127 Z3056 127),(R (R (R Z7028 u70 70) u108 108) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4987 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1452,(R (R (R Z5775 u48 48) u100 100) u112 112),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6792 u68 68) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R u127 (R Z3263 u125 125) 127) u128 128),(R (R (R Z7125 u74 74) u94 94) u116 116),(R (R u127 (R Z3263 u125 125) 127) u128 128),(R (R u127 (R Z3263 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R (R Z5078 u78 78) u86 86) u100 100),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6100 u70 70) u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6849 u68 68) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3553,(R (R Z7355 u98 98) u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3637,(R Z7431 u116 116),(R u1 Z91 1)⟩,⟨Z979,(R (R Z5154 u78 78) u100 100),Z979,Z979⟩,⟨(R (R Z1737 u2 2) u42 42),(R Z6136 u74 74),(R (R Z1737 u2 2) u42 42),(R (R Z1737 u2 2) u42 42)⟩,⟨Z2667,(R (R (R Z6868 u68 68) u104 104) u122 122),Z2667,Z2667⟩⟩,⟨⟨(R Z270 u2 2),Z3861,(R (R Z7679 u108 108) u116 116),(R Z270 u2 2)⟩,⟨(R u88 Z1218 88),(R (R Z5282 u84 84) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1833,(R (R Z6636 u104 104) u108 108),Z1833,Z1833⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z6977 u70 70) u108 108),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z585,(R (R (R Z4894 u48 48) u109 109) u112 112),(R (R Z7788 u108 108) u116 116),Z585⟩,⟨Z1404,(R (R Z5608 u100 100) u102 102),Z1404,Z1404⟩,⟨Z2029,(R (R (R Z6741 u68 68) u74 74) u104 104),Z2029,Z2029⟩,⟨Z3071,(R Z7070 u74 74),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5017 u48 48) u100 100) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1503,(R (R (R Z5828 u48 48) u109 109) u112 112),Z1503,Z1503⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R Z6824 u68 68) u108 108),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,⟨Z3324,(R (R (R Z7136 u74 74) u98 98) u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z159,Z3644,(R (R Z7480 u108 108) u116 116),Z159⟩,⟨Z1048,(R (R (R Z5198 u84 84) u86 86) u100 100),Z1048,Z1048⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z6242,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6889 u70 70) u74 74),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z360,(R Z4741 u100 100),(R (R (R Z7717 u94 94) u104 104) u122 122),Z360⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5363 u86 86) u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1837,(R (R Z6715 u68 68) u70 70),Z1837,Z1837⟩,⟨(R u113 (R u105 Z2958 105) 113),(R (R Z6984 u70 70) u94 94),(R u113 (R u105 Z2958 105) 113),(R u113 (R u105 Z2958 105) 113)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4927 u84 84) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1414,(R (R Z5663 u100 100) u102 102),Z1414,Z1414⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u109 109),(R (R Z6776 u68 68) u116 116),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u109 109),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u109 109)⟩,⟨Z3091,(R (R Z7081 u74 74) u122 122),Z3091,Z3091⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5052 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5992 u68 68) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R (R (R Z6834 u68 68) u94 94) u108 108),Z2594,Z2594⟩,⟨Z3420,(R (R (R Z7155 u74 74) u104 104) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3763,(R Z7635 u94 94),(R u1 Z200 1)⟩,⟨Z1084,(R (R Z5237 u84 84) u100 100),Z1084,Z1084⟩,⟨Z1822,(R Z6440 u116 116),Z1822,Z1822⟩,⟨(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),(R (R (R Z6898 u70 70) u74 74) u116 116),(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118),(R u118 (R (R (R Z2802 u86 86) u102 102) u114 114) 118)⟩⟩,⟨⟨Z460,(R (R Z4774 u84 84) u100 100),(R (R Z7734 u98 98) u104 104),Z460⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z5379 u86 86) u100 100),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R (R (R Z1922 u69 69) u97 97) u102 102) u109 109),(R (R (R Z6720 u68 68) u70 70) u94 94),(R (R (R (R Z1922 u69 69) u97 97) u102 102) u109 109),(R (R (R (R Z1922 u69 69) u97 97) u102 102) u109 109)⟩,⟨(R u63 Z3025 63),(R (R (R Z6998 u70 70) u98 98) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u90 Z1433 90),(R (R Z5748 u48 48) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2252,(R (R Z6786 u68 68) u104 104),Z2252,Z2252⟩,⟨(R u127 Z3257 127),(R (R Z7113 u74 74) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z922,(R (R Z5071 u78 78) u84 84),Z922,Z922⟩,⟨Z1606,(R (R Z6064 u70 70) u98 98),Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R (R (R Z6841 u68 68) u98 98) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3515,(R Z7332 u94 94),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z262,Z3828,(R (R Z7642 u94 94) u122 122),Z262⟩,⟨(R u88 Z1161 88),(R (R (R Z5268 u84 84) u100 100) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1829,(R (R Z6552 u98 98) u108 108),Z1829,Z1829⟩,⟨(R u127 Z2846 127),(R (R Z6922 u70 70) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z567,(R (R Z4859 u100 100) u102 102),(R (R (R Z7749 u98 98) u104 104) u108 108),Z567⟩,⟨Z1399,(R Z5444 u100 100),Z1399,Z1399⟩,⟨Z1937,(R (R (R Z6728 u68 68) u70 70) u116 116),Z1937,Z1937⟩,⟨(R u127 Z3057 127),(R (R (R Z7035 u70 70) u116 116) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4992 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R (R Z5779 u48 48) u100 100) u109 109) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6807 u68 68) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R (R (R Z7127 u74 74) u94 94) u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R (R Z5084 u48 48) u78 78) u86 86) u112 112),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6106 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6851 u68 68) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3613,(R Z7370 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3639,(R (R Z7446 u98 98) u104 104),(R u1 Z104 1)⟩,⟨Z980,(R (R Z5155 u78 78) u100 100),Z980,Z980⟩,⟨Z1788,(R Z6140 u74 74),Z1788,Z1788⟩,⟨Z2668,(R (R (R Z6875 u68 68) u108 108) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u79 Z334 79),Z3864,(R (R (R Z7690 u94 94) u98 98) u104 104),(R u79 Z334 79)⟩,⟨(R u88 Z1228 88),(R (R Z5283 u84 84) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1834,(R (R Z6644 u104 104) u116 116),Z1834,Z1834⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z6979 u70 70) u116 116),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R (R Z4911 u78 78) u100 100),(R (R Z7800 u104 104) u116 116),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨Z1411,(R Z5615 u100 100),Z1411,Z1411⟩,⟨Z2033,(R (R (R Z6745 u68 68) u74 74) u116 116),Z2033,Z2033⟩,⟨Z3085,(R (R Z7072 u74 74) u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z789 79),(R Z5019 u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1508,(R (R (R Z5853 u48 48) u109 109) u112 112),Z1508,Z1508⟩,⟨(R u49 Z2543 49),(R (R Z6826 u68 68) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R (R Z7149 u74 74) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z160,Z3661,(R (R Z7487 u116 116) u122 122),Z160⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z6246,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R (R Z6890 u70 70) u74 74) u94 94),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z366,Z4749,(R (R (R Z7724 u94 94) u108 108) u116 116),Z366⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5371 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z1838,(R (R Z6716 u68 68) u70 70),Z1838,Z1838⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R (R Z6985 u70 70) u94 94) u104 104),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z688,(R (R (R Z4933 u48 48) u84 84) u112 112),Z688,Z688⟩,⟨(R u90 Z1421 90),(R Z5664 u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2240 u108 108),(R Z6780 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3096,(R Z7099 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5057 u78 78) u84 84) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6012 u68 68) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R (R Z7157 u74 74) u104 104) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,(R (R Z7636 u94 94) u104 104),(R u1 Z201 1)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R Z5248 u84 84) u100 100),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨Z1824,(R (R Z6496 u94 94) u98 98),Z1824,Z1824⟩,⟨(R u63 Z2814 63),(R (R (R Z6900 u70 70) u74 74) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),(R (R Z4789 u86 86) u100 100),(R (R Z7736 u98 98) u108 108),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,⟨Z1376,(R (R Z5380 u86 86) u100 100),Z1376,Z1376⟩,⟨Z1925,(R (R (R Z6721 u68 68) u70 70) u98 98),Z1925,Z1925⟩,⟨(R u127 Z3045 127),(R (R Z7013 u70 70) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4949 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u90 Z1436 90),(R (R Z5758 u100 100) u102 102),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2262,(R (R Z6788 u68 68) u108 108),Z2262,Z2262⟩,⟨(R u127 Z3258 127),(R (R (R Z7118 u74 74) u94 94) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z940,(R (R Z5075 u78 78) u86 86),Z940,Z940⟩,⟨(R u88 Z1649 88),(R (R Z6084 u70 70) u108 108),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2633 113),(R (R (R Z6843 u68 68) u98 98) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R Z7338 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z263,Z3847,(R (R Z7647 u98 98) u108 108),Z263⟩,⟨Z1181,(R (R Z5269 u84 84) u100 100),Z1181,Z1181⟩,⟨Z1830,(R (R Z6560 u98 98) u116 116),Z1830,Z1830⟩,⟨(R u127 Z2849 127),(R (R Z6925 u70 70) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z579,(R Z4860 u100 100),(R (R (R Z7751 u98 98) u104 104) u116 116),Z579⟩,⟨Z1401,(R (R Z5464 u100 100) u102 102),Z1401,Z1401⟩,⟨Z1978,(R (R (R Z6730 u68 68) u70 70) u122 122),Z1978,Z1978⟩,⟨(R u127 Z3061 127),(R Z7059 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z5002 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5784 u48 48) u100 100) u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6811 u68 68) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R (R Z7129 u74 74) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z5128 u78 78) u100 100),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6108 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,(R (R Z6853 u68 68) u116 116),Z2664,Z2664⟩,⟨Z3620,(R (R Z7389 u108 108) u116 116),Z3620,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9142 ok9142)
