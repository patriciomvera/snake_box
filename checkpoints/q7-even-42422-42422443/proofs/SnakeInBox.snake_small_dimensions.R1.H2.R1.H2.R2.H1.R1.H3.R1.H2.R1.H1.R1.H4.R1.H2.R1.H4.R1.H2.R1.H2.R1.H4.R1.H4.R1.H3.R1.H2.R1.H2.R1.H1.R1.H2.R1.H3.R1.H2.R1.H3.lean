import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 837765192095268910) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772278987) (lf 1062972121162809418) (lf 15772278987) (lf 15772278987)) (node (lf 16443662515) (lf 1098971775351783466) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 1080943082922737680) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 860264503768612872) (lf 26941189365801) (lf 26941189365801)) (node (lf 118211795902611) (lf 909801896485978120) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846250203) (lf 9002839868166017318962) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 2031668) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 122605479002132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 7305676342096147333132) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 9003074065242245660740) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414155484147122316) (lf 1135023664799907868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551351550108) (lf 120959097602096) (lf 138551351550108) (lf 138551351550108)) (node (lf 16040943819) (lf 8560117993903508357140) (lf 16040943819) (lf 16040943819)) (lf 3506491))) (node (node (node (lf 873778601320824964) (lf 16644595756) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12416524425) (lf 1135043457217167406) (lf 12416524425) (lf 12416524425)) (node (lf 15906513093) (lf 1099008064269221996) (lf 15906513093) (lf 15906513093)) (node (lf 139104664576213) (lf 828760191729549360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731940491) (lf 981901276663726096) (lf 9731940491) (lf 9731940491)) (node (lf 35737416572945) (lf 1004410478170505224) (lf 35737416572945) (lf 35737416572945)) (node (lf 134705007206549) (lf 7674674271766769500168) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067180221) (lf 8560172056890246201400) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 116558702747780) (lf 138551351017536) (lf 116558702747780) (lf 116558702747780)) (node (lf 136352328261800) (lf 860280998456541222) (lf 136352328261800) (lf 136352328261800)) (node (lf 7852564549) (lf 7305739392490930634764) (lf 7852564549) (lf 7852564549)) (lf 3293453)) (node (node (lf 1826971) (lf 7084333443002902364200) (lf 1826971) (lf 1826971)) (node (lf 141300197728417) (lf 1062954527366152242) (lf 141300197728417) (lf 141300197728417)) (node (lf 139104396091621) (lf 8707745989688981749780) (lf 139104396091621) (lf 139104396091621)) (lf 3293515))) (node (node (node (lf 13221666949) (lf 138548129792016) (lf 13221666949) (lf 13221666949)) (node (lf 128655344124075) (lf 1135039055815114804) (lf 128655344124075) (lf 128655344124075)) (node (lf 12322920481182758551566) (lf 6789068426640514777096) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712130743) (lf 891816085010481200) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 11274715176) (lf 11745222791) (lf 11745222791)) (node (lf 133053122240658) (lf 1004384090159480844) (lf 133053122240658) (lf 133053122240658)) (node (lf 50033349713947) (lf 8560172030501967134728) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872510601273245884) (lf 8117450201319434911804) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361547) (lf 756690502258327580) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 1098983323579875366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257863) (lf 8707754992490189996044) (lf 15638257863) (lf 15638257863)) (lf 3211559)) (node (node (lf 12953329809) (lf 1135002771930857516) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 1044940129527726140) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 828753594659766310) (lf 16040911023) (lf 16040911023)) (lf 3473761))) (node (node (node (lf 1122313) (lf 783705503087034384) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059404) (lf 9298239982621621616704) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7583965263) (lf 8117315064743311228936) (lf 7583965263) (lf 7583965263)) (node (lf 1153058410315284664) (lf 1044943972181000240) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 114909770817677) (lf 2031660) (lf 114909770817677) (lf 114909770817677)) (node (lf 93694038668630720082395158) (lf 1004413776973873164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766813) (lf 666609713886167052) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 9003056046445689634876) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663780156267462668) (lf 116558701953052) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311925) (lf 1098983323848310826) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904835899561) (lf 828743699055116308) (lf 136904835899561) (lf 136904835899561)) (lf 3457327)) (node (node (lf 88859811120685952352403462) (lf 1080969471201902636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047012361) (lf 1099000917779185732) (lf 7047012361) (lf 7047012361)) (node (lf 141303419347177) (lf 8560172046994641551398) (lf 141303419347177) (lf 141303419347177)) (lf 3285391)))) (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 57728186064937) (lf 1135002771930906670) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634058124478159274122) (lf 1004423677142073424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315699) (lf 7674692304856976687146) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 8855274904083629555728) (lf 13624500363) (lf 13624500363)) (node (lf 35737416622121) (lf 860278797419986952) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056162730178) (lf 1044909887320358920) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2072701) (lf 9002857882564526833714) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 14228570166) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 1004403881905946644) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876163) (lf 828739301008605196) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 9003056054142271029322) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 1135043456009207836) (lf 221207) (lf 221207)) (node (lf 516143) (lf 129757338239024) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 7305757411287486660628) (lf 15772246187) (lf 15772246187)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 138552827412515) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 1080963973643681844) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906513037) (lf 6272523563778688778248) (lf 15906513037) (lf 15906513037)) (node (lf 139104664461525) (lf 1044932977064558640) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537279629) (lf 1117012564019724304) (lf 10537279629) (lf 10537279629)) (node (lf 91880723694654925561987088) (lf 1004413776705437704) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098995421161226388) (lf 7231970428395444469768) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224653533) (lf 8707773031077955321912) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642899) (lf 1753300) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 1004400584578973734) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1908965) (lf 7305757406889440149516) (lf 1908965) (lf 1908965)) (lf 3490065)) (node (node (lf 1564815) (lf 8855301938875533361192) (lf 1564815) (lf 1564815)) (node (lf 1153027620231151776) (lf 1004410481391730744) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1135039063399416036) (lf 9002920916466635718676) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490127))) (node (node (node (lf 4764803079) (lf 963856091828158480) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350187) (lf 8855301948771138011194) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912858300559) (lf 8117233999950018412552) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577781943) (lf 1062952873400696880) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 14362673192) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 1004396184787566604) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191345281055680184474) (lf 8560181037701221892104) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 7674737350748855124028) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 864776894657429532) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 860285396771553322) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577781959) (lf 8560280119092047478796) (lf 16577781959) (lf 16577781959)) (lf 3162411)) (node (node (lf 417827) (lf 131948911951916) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 891820491177246788) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129722695761) (lf 1044926379994775590) (lf 62129722695761) (lf 62129722695761)) (lf 3162467))) (node (node (node (lf 92918464454789) (lf 927820693310373904) (lf 92918464454789) (lf 92918464454789)) (node (lf 91276186993368266130636814) (lf 1135023668155351118) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 925777) (lf 765686706665242632) (lf 925777) (lf 925777)) (node (lf 2056315) (lf 1098992666072973360) (lf 2056315) (lf 2056315))) (node (node (lf 936828446616682632) (lf 105564793733166) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730988573316399126) (lf 1004423672578670604) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353181) (lf 7674512144379207122956) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 8560181070686570725444) (lf 1958079) (lf 1958079))) (node (node (lf 103914386186381) (lf 7084387479601361141788) (lf 103914386186381) (lf 103914386186381)) (node (lf 33538661785629) (lf 122607894986800) (lf 33538661785629) (lf 33538661785629)) (node (lf 1080992019110461608) (lf 990873288056373268) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244337)) (node (node (lf 100616656707719) (lf 136353266909228) (lf 100616656707719) (lf 100616656707719)) (node (lf 860229) (lf 1004417079401119814) (lf 860229) (lf 860229)) (node (lf 1153054011731837160) (lf 9002947947960004640806) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3457393)))) (node (node (node (node (lf 1106053) (lf 1597484) (lf 1106053) (lf 1106053)) (node (lf 10920940896786848227366) (lf 9297996778346138517550) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14027415693) (lf 1099000918584492112) (lf 14027415693) (lf 14027415693)) (node (lf 68727329300533) (lf 9002857878166480322602) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 24740957921293) (lf 963875883037753360) (lf 24740957921293) (lf 24740957921293)) (node (lf 62126769446959) (lf 122604673695752) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056095482002) (lf 6936777487219280986120) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329235005) (lf 9002947954557074407474) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1243022085866012676) (lf 105565599039546) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 136902151184567) (lf 1004411578487455764) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990851) (lf 990868890009862156) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 9003074071839315427408) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 864783491727196200) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 1004403883919212594) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408036) (lf 8117414150532183326740) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 95667175669776) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 1135009369000722484) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906611341) (lf 7231754255613330292744) (lf 15906611341) (lf 15906611341)) (node (lf 1135041812513980628) (lf 891813885987192880) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5301739535) (lf 105563585773596) (lf 5301739535) (lf 5301739535)) (node (lf 63225878470707) (lf 990896930509520904) (lf 63225878470707) (lf 63225878470707)) (node (lf 118211661586583) (lf 7748479262460251439112) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527037) (lf 8560280143281303289912) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 963870385950048390) (lf 16913170556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648923) (lf 1004406082137194534) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443547845) (lf 8707709956493916209164) (lf 16443547845) (lf 16443547845)) (lf 3293461)) (node (node (lf 2214830097) (lf 9298239969427482083368) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 1062972119954849848) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 8560280123490093989908) (lf 7449731119) (lf 7449731119)) (lf 3277139))) (node (node (node (lf 11208302727) (lf 756683905188560912) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723179) (lf 1135043458022473786) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 6272640657369000624136) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775554745) (lf 936856480001851440) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 44533509398537) (lf 426028) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412501) (lf 860288693293219852) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 8707800026287440527368) (lf 1810525) (lf 1810525)) (node (lf 2105591) (lf 8117504244514963456060) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 136349911187484) (lf 1286173) (lf 1286173)) (node (lf 33539064504365) (lf 882810541734133802) (lf 33539064504365) (lf 33539064504365)) (node (lf 1908841) (lf 747678905225494548) (lf 1908841) (lf 1908841)) (lf 3326251)) (node (node (lf 15302197380) (lf 1080963973643681836) (lf 15302197380) (lf 15302197380)) (node (lf 581701) (lf 936856487451033668) (lf 581701) (lf 581701)) (node (lf 111225898279995991999184976) (lf 8707691956389057855526) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3211625))) (node (node (node (lf 92368641532038) (lf 1134986279256424464) (lf 92368641532038) (lf 92368641532038)) (node (lf 91277957943849737030778894) (lf 131955758366832) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948559) (lf 7305676339897124077576) (lf 16174948559) (lf 16174948559)) (node (lf 8389615675) (lf 1098999263142838320) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 16644423726) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1062972117002059788) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827023) (lf 747674507178983436) (lf 1827023) (lf 1827023)) (node (lf 1056893) (lf 8560226106682844512324) (lf 1056893) (lf 1056893))) (node (node (lf 103914386137229) (lf 9297996768450533867548) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187741) (lf 122608700391472) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925227) (lf 6789203541226405904404) (lf 1925227) (lf 1925227)) (lf 3424567)) (node (node (lf 819750800968704134) (lf 16644735020) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 663561) (lf 1062958376529264710) (lf 663561) (lf 663561)) (node (lf 1153054011597586640) (lf 801734195516145706) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3178869)))) (node (node (node (node (lf 1138823) (lf 2031683) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 1080981569990950958) (lf 15637749927) (lf 15637749927)) (node (lf 15906611403) (lf 1044956072647655516) (lf 15906611403) (lf 15906611403)) (node (lf 13724936101522781798452) (lf 8707746001783609655338) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9887652997286160605194) (lf 954876380364521488) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 62125695672361) (lf 1004403881100640264) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704470319301) (lf 6936804508817045258248) (lf 134704470319301) (lf 134704470319301)) (node (lf 114852675792886373586534460) (lf 8707709980683172020280) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85771907383428) (lf 113262583201856) (lf 85771907383428) (lf 85771907383428)) (node (lf 1116998273120780456) (lf 1004423673115541524) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7852597349) (lf 8560090967907697573900) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 1826977) (lf 136350716493864) (lf 1826977) (lf 1826977)) (node (lf 96718788228421268288176160) (lf 1004410480989077554) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 13429788193594314358828) (lf 7305793440084505690132) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 14228258832) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649227) (lf 116562057609268) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062970471896088716) (lf 8559919828922833928200) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7986798647) (lf 1044936275599491120) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745239183) (lf 16644276252) (lf 11745239183) (lf 11745239183)) (node (lf 133603213631667) (lf 1062954524547579912) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553853078) (lf 9002857859474782650376) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872513900345131196) (lf 9003074058645175894072) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6107144219) (lf 138553095848026) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 1004423674323501094) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 8117450174931155845132) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 270353) (lf 864786790262095916) (lf 270353) (lf 270353)) (node (lf 1728707) (lf 1004413780195098684) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 9003074038853966594068) (lf 16175194287) (lf 16175194287)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 7084306408210998558736) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 136353670496320) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125265038) (lf 6936723444023752441864) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641238713) (lf 1062957271447273520) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 114908697059469) (lf 13825065004) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524299797) (lf 1004410478438940684) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832853205) (lf 9003001974662858768392) (lf 14832853205) (lf 14832853205)) (node (lf 2056439) (lf 8560280145480326545468) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 7084333436405832597532) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 990896932791222314) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789404841) (lf 9002758786880050085908) (lf 132506789404841) (lf 132506789404841)) (lf 3457325)) (node (node (lf 30239724216359) (lf 136351924568108) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047094343) (lf 1044942878508122180) (lf 7047094343) (lf 7047094343)) (node (lf 111225898279994892218925104) (lf 8560136018197622521894) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3195245))) (node (node (node (lf 5033271307) (lf 1116988374763552784) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 1135039061720793200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422773392) (lf 828737101985349640) (lf 131955422773392) (lf 131955422773392)) (node (lf 16980599003) (lf 6936804531906789441586) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 13825065012) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1004393986301149204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 765688905688498188) (lf 942181) (lf 942181)) (node (lf 1056833) (lf 8707854102468317904964) (lf 1056833) (lf 1056833))) (node (node (lf 6936696433977169445004) (lf 954876381169827868) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105565801365660) (lf 114362027737136) (lf 105565801365660) (lf 105565801365660)) (node (lf 16040960235) (lf 7453313349478921994260) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 1035927981531652230) (lf 136355548889132) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175256455500754599946) (lf 1004417079669555274) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 909820588183650346) (lf 7718199347) (lf 7718199347)) (lf 3449251))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 864786790262145070) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 1099000918181838922) (lf 13893197963) (lf 13893197963)) (node (lf 16577880275) (lf 8707691958588081111082) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 1134986279256490000) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 1004379691844468744) (lf 35737416622125) (lf 35737416622125)) (node (lf 133605361361107) (lf 936823494652854280) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846250171) (lf 7674692309255023198258) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 16912449588) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 860285395295158292) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 8560054939110678544396) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 8560226107782356140102) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615890572) (lf 1117012564825030684) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 532543) (lf 127556167467056) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 8707691946493453205524) (lf 16040943787) (lf 16040943787)) (lf 3522875))) (node (node (node (lf 1089541) (lf 116561117970467) (lf 1089541) (lf 1089541)) (node (lf 15637881001) (lf 837769590141796404) (lf 15637881001) (lf 15637881001)) (node (lf 14027366541) (lf 1099008066416705644) (lf 14027366541) (lf 14027366541)) (node (lf 139104933028069) (lf 846774590507466800) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246859) (lf 1080980468466057232) (lf 10537246859) (lf 10537246859)) (node (lf 62126769446953) (lf 891817738707189768) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704470204565) (lf 8560117987306438590472) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067049149) (lf 8707746009480191049784) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1237015) (lf 14228766798) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 105014500917286) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 8560117989505461846028) (lf 15906709733) (lf 15906709733)) (lf 3326221)) (node (node (lf 1237135) (lf 8855220874082240544808) (lf 1237135) (lf 1237135)) (node (lf 869299194305118368) (lf 860290895269298232) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175177957) (lf 9002893894868871446548) (lf 16175177957) (lf 16175177957)) (lf 3342667))) (node (node (node (lf 1613957) (lf 702640709660016656) (lf 1613957) (lf 1613957)) (node (lf 128654538793098) (lf 8855301946572114755638) (lf 128654538793098) (lf 128654538793098)) (node (lf 12322920481182758518798) (lf 6936642379230459625480) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880279) (lf 936852081955274800) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 100066832859176) (lf 13892706439) (lf 13892706439)) (node (lf 133053390676114) (lf 860278797688422412) (lf 133053390676114) (lf 133053390676114)) (node (lf 12765696388745191309338) (lf 8707745983091911983112) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056891) (lf 8560172059089269456956) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 7084306414808068325404) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 1099000915765919782) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638257831) (lf 8117504218126684389388) (lf 15638257831) (lf 15638257831)) (lf 3227943)) (node (node (lf 105563922071696) (lf 102258474123308) (lf 105563922071696) (lf 105563922071696)) (node (lf 127008023109831) (lf 1062954528037240892) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 846767993437683750) (lf 16040714415) (lf 16040714415)) (lf 3490145))) (node (node (node (lf 2751602697) (lf 79168327221264) (lf 2751602697) (lf 2751602697)) (node (lf 11068532865974057410572) (lf 1135043458425126976) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7583965263) (lf 8560036922513145774088) (lf 7583965263) (lf 7583965263)) (node (lf 1121531563521933496) (lf 1044946171204288560) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 114909770817673) (lf 16912449580) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407855654) (lf 936853735249412108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353237) (lf 6789068428839538032652) (lf 16980353237) (lf 16980353237)) (node (lf 2023647) (lf 9003074060844199149628) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736230924) (lf 1080949679992504348) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221912093) (lf 105015306240048) (lf 35738221912093) (lf 35738221912093)) (node (lf 136905372803241) (lf 846758097833033748) (lf 136905372803241) (lf 136905372803241)) (lf 3506479)) (node (node (lf 100617059377319) (lf 136352327270444) (lf 100617059377319) (lf 100617059377319)) (node (lf 663621) (lf 909835989198389318) (lf 663621) (lf 663621)) (node (lf 132507057856721) (lf 8707745999584586399782) (lf 132507057856721) (lf 132507057856721)) (lf 3375473)))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 57727649128457) (lf 7084369475098456277038) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027415749) (lf 1044949475577888848) (lf 14027415749) (lf 14027415749)) (node (lf 16309182643) (lf 8117414162626811232298) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 1116994971833417744) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189333009) (lf 1004393985495842824) (lf 26941189333009) (lf 26941189333009)) (node (lf 8043744303020015894674) (lf 1062924286098276360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926889558125) (lf 8707746006181656166450) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 860290892853379092) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925351) (lf 846753699786522636) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 8707854109065387671632) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 783718697226567720) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 134153237332016) (lf 1581247) (lf 1581247)) (node (lf 9224444023324234301610) (lf 7453331363877431509012) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 136355548889123) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 864793387331960884) (lf 1400875) (lf 1400875)) (node (lf 15906611397) (lf 630578717843881992) (lf 15906611397) (lf 15906611397)) (node (lf 1135043461982863588) (lf 1062947375842476080) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537246853) (lf 1117024658647810064) (lf 10537246853) (lf 10537246853)) (node (lf 91882494582086001678942224) (lf 936853734980976648) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002017000365523092) (lf 7305757404690416893960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224653501) (lf 8560226100085774745656) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159239) (lf 14631469146) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 860288695038050342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 7453331359479384997900) (lf 16443613413) (lf 16443613413)) (lf 3522833)) (node (node (lf 1826959) (lf 1116998271978962984) (lf 1826959) (lf 1826959)) (node (lf 1153027620231119008) (lf 1004411580903374904) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 8117504222524730900500) (lf 1957999) (lf 1957999)) (lf 3539279))) (node (node (node (lf 4765048839) (lf 8855139796094808195088) (lf 4765048839) (lf 4765048839)) (node (lf 26941055131661) (lf 9298023806540972556346) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967751) (lf 8559955857719852957704) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577650871) (lf 1098981670956531760) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175837705) (lf 131952670539816) (lf 26939175837705) (lf 26939175837705)) (node (lf 64325255864371) (lf 105012756086796) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675162) (lf 8707754990291166740488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 8560181066288524214332) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 116558701887516) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 860288695306485802) (lf 35738222026797) (lf 35738222026797)) (node (lf 16577781927) (lf 8707908114877520871436) (lf 16577781927) (lf 16577781927)) (lf 3195179)) (node (node (lf 15369314437) (lf 138546787024940) (lf 15369314437) (lf 15369314437)) (node (lf 1035945575395639430) (lf 1004411581708681284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722695729) (lf 1098969576328527910) (lf 62129722695729) (lf 62129722695729)) (lf 3228003))) (node (node (node (lf 756683911430455428) (lf 116557896581136) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91277957943850287122169894) (lf 1117024662808559694) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 663569) (lf 6789167505832317108232) (lf 663569) (lf 663569)) (node (lf 8389615731) (lf 1062964968028782640) (lf 8389615731) (lf 8389615731))) (node (node (lf 936836693155233932) (lf 14228504622) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107957927) (lf 1044940126306500620) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763703452) (lf 8559955859918876213260) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445859000902036996286) (lf 8707755023276515573828) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 954865386053386268) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810925) (lf 105015977410608) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117020816129425576) (lf 1044916484390125588) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162419)) (node (node (lf 127005875314855) (lf 14363033644) (lf 127005875314855) (lf 127005875314855)) (node (lf 565257) (lf 1004418178912763974) (lf 565257) (lf 565257)) (node (lf 1085498367919587536) (lf 8560280133385698639910) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 1736771) (lf 1138821) (lf 1138821)) (node (lf 10920940896786848227336) (lf 8855301942174068244526) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 14832722117) (lf 1004423677276291154) (lf 14832722117) (lf 14832722117)) (node (lf 1675407238955417700) (lf 7305793452179133595690) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 80999653353768227677749252) (lf 8855301925681393827856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688721) (lf 860285394489851912) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510330785989) (lf 8560090965708674318344) (lf 121510330785989) (lf 121510330785989)) (node (lf 68726792364093) (lf 8707908135768241799218) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182836931262867980292) (lf 14228602938) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136901614297257) (lf 1004413777510744084) (lf 136901614297257) (lf 136901614297257)) (node (lf 1089999768121016514) (lf 1044912086343614476) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293443) (lf 9003056064037875679324) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 116559507193896) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 860290894866645042) (lf 1581121) (lf 1581121)) (node (lf 13429734148749317144620) (lf 8560136008302017871892) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 9664102416) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 116561117970484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472298791108) (lf 7305541231908302716936) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1135043461982748884) (lf 909828284765110320) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5301985295) (lf 14228357148) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 1004423672310235144) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 8117414143935113560072) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664395965) (lf 8707854095871248138296) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 16107880560) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 882810541465698342) (lf 138001394393267) (lf 138001394393267)) (node (lf 2007269) (lf 9002857861673805905932) (lf 2007269) (lf 2007269)) (lf 3326229)) (node (node (lf 4362346525) (lf 95661001654316) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 1099000916973879352) (lf 1614019) (lf 1614019)) (node (lf 16175194347) (lf 9003001981259928535060) (lf 16175194347) (lf 16175194347)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 6420223621556246741008) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 954876383585747008) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 747672308155727880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775456441) (lf 945863679390810160) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907429036952849072140) (lf 12214255660) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 33538930286613) (lf 1004403881369075724) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389369947) (lf 9002947931467330224136) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 8560226102284798001212) (lf 2105583) (lf 2105583))) (node (node (lf 18143888187405) (lf 1134992876326191132) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064504349) (lf 891817740988891178) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584161833) (lf 6789149498030877360148) (lf 7584161833) (lf 7584161833)) (lf 3375405)) (node (node (lf 15302197380) (lf 864793387331960876) (lf 15302197380) (lf 15302197380)) (node (lf 7047012421) (lf 1004417079266902084) (lf 7047012421) (lf 7047012421)) (node (lf 111225344864161882050265136) (lf 7231970444888118886438) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3228009))) (node (node (node (lf 92368641532036) (lf 6715398548333900709904) (lf 92368641532036) (lf 92368641532036)) (node (lf 96218744414351) (lf 1080983771564343386) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448465) (lf 8560054936911655288840) (lf 14027448465) (lf 14027448465)) (node (lf 8255135803) (lf 1062977062656868400) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 12214255668) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 1098983321835044876) (lf 135802102669479) (lf 135802102669479)) (node (lf 761937) (lf 6936723446222775697420) (lf 761937) (lf 761937)) (node (lf 8658067521) (lf 8707800059272789360708) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572181645) (lf 954868684588318748) (lf 121506572181645) (lf 121506572181645)) (node (lf 139101174472891) (lf 108864469516336) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315742795) (lf 6936777493816350752788) (lf 7315742795) (lf 7315742795)) (lf 3473719)) (node (node (lf 1035927981531660455) (lf 138552693194796) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7047094281) (lf 1062972120894373958) (lf 7047094281) (lf 7047094281)) (node (lf 1990771) (lf 828755793683021866) (lf 1990771) (lf 1990771)) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 2031811) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 9298140893534214635566) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832722061) (lf 1062972122370768988) (lf 14832722061) (lf 14832722061)) (node (lf 1675407238955302964) (lf 8560181056392919564330) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 9887652997285959254020) (lf 8855364976076177129488) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605713) (lf 860290892048072712) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112149942421) (lf 7231952413996934955016) (lf 117112149942421) (lf 117112149942421)) (node (lf 139105067245805) (lf 9002857885863061717048) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 116558702747794) (lf 14228652096) (lf 116558702747794) (lf 116558702747794)) (node (lf 136352328261814) (lf 1044940126843371540) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047258181) (lf 8707664920497642422284) (lf 7047258181) (lf 7047258181)) (lf 3178765)) (node (node (lf 1269911) (lf 1134999473395957800) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268019740704) (lf 1004411580500721714) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 139104396091627) (lf 7674728321559367811092) (lf 139104396091627) (lf 139104396091627)) (lf 3342661))) (node (node (node (lf 1155205) (lf 14362476560) (lf 1155205) (lf 1155205)) (node (lf 129205167055019) (lf 119860995244084) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472298741900) (lf 8707493781512778776584) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16712130803) (lf 1062950674377408560) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 138548935098396) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 1062972116733624328) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798001593970114710) (lf 7305793433487435923464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 7305793462074738245692) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959644179) (lf 16644964464) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 1044940128051331110) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 8560172032700990390284) (lf 7047274535) (lf 7047274535)) (lf 3522845)) (node (node (lf 532513) (lf 116559909863468) (lf 532513) (lf 532513)) (node (lf 1613893) (lf 1004417078730031164) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 765703199339659302) (lf 16040943823) (lf 16040943823)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 8855193839290336739344) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 1135023667215827008) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092016033906830) (lf 7231871349203642138632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956185273) (lf 1098986069003108400) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 114908697059465) (lf 1736748) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716799950966136882) (lf 891817738975625228) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733455517) (lf 8707908112678497615880) (lf 121510733455517) (lf 121510733455517)) (node (lf 2056431) (lf 8707854098070271393852) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 1116988375568859164) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 1044940128319766570) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835915945) (lf 765693303735009300) (lf 136904835915945) (lf 136904835915945)) (lf 3359023)) (node (node (lf 88859811120685952419553314) (lf 1135009369000722476) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5436399625) (lf 1062957277017636932) (lf 5436399625) (lf 5436399625)) (node (lf 132507192107241) (lf 8707709970787567370278) (lf 132507192107241) (lf 132507192107241)) (lf 3244397))) (node (node (node (lf 5033517067) (lf 819734300642934800) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260774) (lf 136354073329754) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470512453668770955282) (lf 846751500763267080) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980598971) (lf 7674674294856513683506) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 1736756) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 860280997248581652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 6567806579146423091212) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 9003002007648207601732) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117288054694580748428) (lf 1117005967755165724) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138551351550138) (lf 122609505796144) (lf 138551351550138) (lf 138551351550138)) (node (lf 16846266603) (lf 7674674278363839266836) (lf 16846266603) (lf 16846266603)) (lf 3391803)) (node (node (lf 1384489) (lf 1135039055815114796) (lf 1384489) (lf 1384489)) (node (lf 12175328513094792527882) (lf 1004418179181199434) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896691) (lf 990885382684278826) (lf 16577896691) (lf 16577896691)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 116559909912622) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772377291) (lf 1004418179583852624) (lf 15772377291) (lf 15772377291)) (node (lf 16577880243) (lf 7231970447087142141994) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 7084369458605781860368) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 860268901815189512) (lf 26941189365777) (lf 26941189365777)) (node (lf 120410819158163) (lf 945830694041813000) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846119099) (lf 8117414167024857743410) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 1004400583371014164) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 8707628891700623392780) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 8560280150977884684358) (lf 17248952513) (lf 17248952513))) (node (node (lf 270363) (lf 1117024659453116444) (lf 270363) (lf 270363)) (node (lf 516155) (lf 127558314950704) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 9002839851673342902292) (lf 16846250187) (lf 16846250187)) (lf 3350935))) (node (node (node (lf 872488965) (lf 116561117995072) (lf 872488965) (lf 872488965)) (node (lf 15637749897) (lf 864791188308672564) (lf 15637749897) (lf 15637749897)) (node (lf 15906611409) (lf 5460866824533992112136) (lf 15906611409) (lf 15906611409)) (node (lf 139104933028053) (lf 882803388063301680) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86321394720901) (lf 136353670103056) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695639569) (lf 1004411577682149384) (lf 62125695639569) (lf 62125695639569)) (node (lf 1098999269653364932) (lf 8707691939896383438856) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141304224719085) (lf 8560181064089500958776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691175955) (lf 131955220676686) (lf 3691175955) (lf 3691175955)) (node (lf 33539064487979) (lf 122606686961702) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443580645) (lf 8707691942095406694412) (lf 16443580645) (lf 16443580645)) (lf 3375377)) (node (node (lf 1564823) (lf 819747494782468136) (lf 1564823) (lf 1564823)) (node (lf 1153027620231151800) (lf 1004406083345154104) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980517101) (lf 8560181044298291658772) (lf 16980517101) (lf 16980517101)) (lf 3359055))) (node (node (node (lf 1105927) (lf 7084252365015470014480) (lf 1105927) (lf 1105927)) (node (lf 128655344099466) (lf 136353670414390) (lf 128655344099466) (lf 128655344099466)) (node (lf 114912858300615) (lf 7231790284410349322248) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880247) (lf 990895278289027120) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 105564391079976) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322962) (lf 1004393985764278284) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855819) (lf 7674737322161552801800) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 8707746011679214305340) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 85765396987932) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 105014769352746) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911047) (lf 8560226075896518934540) (lf 16040911047) (lf 16040911047)) (lf 3375401)) (node (node (lf 319523) (lf 105557411659820) (lf 319523) (lf 319523)) (node (lf 1035945575865442498) (lf 1062972120223285308) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8855513644349823500462) (lf 882796790993518630) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3514795))) (node (node (node (lf 9740061023700435124228) (lf 837748699420786704) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 981901280824475726) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 8707610875103090622472) (lf 5436465169) (lf 5436465169)) (node (lf 1153058410315186360) (lf 1044949469739221040) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 720655664502898824) (lf 11677368366) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 1004417075508805644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803997) (lf 6936642381429482881036) (lf 14832803997) (lf 14832803997)) (node (lf 2023615) (lf 7674737355146901635140) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 1134992876326256668) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311917) (lf 122607492284464) (lf 68723839311917) (lf 68723839311917)) (node (lf 1117024664621465828) (lf 882786895388868628) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522863)) (node (node (lf 96218610196615) (lf 1135012667535654956) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047094341) (lf 1004413780866187334) (lf 7047094341) (lf 7047094341)) (node (lf 141303419347153) (lf 8560199068592405823526) (lf 141303419347153) (lf 141303419347153)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 8855256906177794457646) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832771275) (lf 1062963874087403600) (lf 14832771275) (lf 14832771275)) (node (lf 2007157) (lf 8560136020396645777450) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 9297996761853464100880) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 860280996443275272) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 1098953083654111240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329366109) (lf 9002893911361545863218) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 29139004465171) (lf 16644489270) (lf 29139004465171) (lf 29139004465171)) (node (lf 1405154423445291048) (lf 1004406080929234964) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1990887) (lf 882782497342357516) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 8707908152260916215888) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 92362466754600) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 134155384815664) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 7674692292762348781588) (lf 1941613) (lf 1941613)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 92368640737296) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 116560715268148) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832672909) (lf 6789032397843495747592) (lf 14832672909) (lf 14832672909)) (node (lf 1135043461982863572) (lf 846777889042399280) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 702640716170477700) (lf 9298239956233342550032) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 1004417075240370184) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 7453331357280361742344) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304224522429) (lf 8707800052675719594040) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429642887) (lf 16107864176) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 1004403883113906214) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676933) (lf 7674692288364302270476) (lf 15906676933) (lf 15906676933)) (lf 3178773)) (node (node (lf 8191210140627507527822) (lf 9298023796645367906344) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 565315) (lf 1004413779926663224) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 8707800032884510294036) (lf 7584211023) (lf 7584211023)) (lf 3162451))) (node (node (node (lf 9597689991) (lf 1116978479158755344) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 1117024661466382394) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912858267791) (lf 8707529810309797806088) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150697582724241866934) (lf 891820483057057840) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 44531361882121) (lf 16644374568) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538661834773) (lf 122604942131212) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029609626) (lf 8707773004689676255240) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093889000144529899582) (lf 8707755018878469062716) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14698111115) (lf 981870486713892892) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026781) (lf 1004403883382341674) (lf 35738222026781) (lf 35738222026781)) (node (lf 15503777959) (lf 9003056020057410568204) (lf 15503777959) (lf 15503777959)) (lf 3244331)) (node (node (lf 1376388) (lf 837769590141796396) (lf 1376388) (lf 1376388)) (node (lf 8486466157489704943750) (lf 909834889686761540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722499121) (lf 8560090982201348735014) (lf 62129722499121) (lf 62129722499121)) (lf 3309923))) (node (node (node (lf 79174032212100) (lf 1080943082922672144) (lf 79174032212100) (lf 79174032212100)) (node (lf 91277957943850287122169870) (lf 9298239990318203011150) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7583965201) (lf 6936741458422261956616) (lf 7583965201) (lf 7583965201)) (node (lf 8389615723) (lf 1044956066809086000) (lf 8389615723) (lf 8389615723))) (node (node (lf 936836693155233928) (lf 14362722350) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107957911) (lf 1044957718492545036) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827035) (lf 8707529812508821061644) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 8707773037675025088580) (lf 2105473) (lf 2105473))) (node (node (lf 103914654638229) (lf 8855274910680699322396) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810909) (lf 122608163455024) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117024664621465768) (lf 1062930883168043028) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3309875)) (node (node (lf 100617059360903) (lf 119860995244076) (lf 100617059360903) (lf 100617059360903)) (node (lf 7046995977) (lf 1004423676470984774) (lf 7046995977) (lf 7046995977)) (node (lf 1153054011731837136) (lf 8707908129171172032550) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3506545)))) (node (node (node (node (lf 1204357) (lf 1736899) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 1116998272381616174) (lf 12416524455) (lf 12416524455)) (node (lf 15906463941) (lf 1062972121699680338) (lf 15906463941) (lf 15906463941)) (node (lf 1675407238955417652) (lf 7674728333653995716650) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 9887580933094851559428) (lf 1116998270368350224) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35737416605737) (lf 1004400582565707784) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206611) (lf 8707664918298619166728) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672658288700) (lf 9003056040948131495986) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117108525670547) (lf 16644522042) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184553) (lf 1004417076045676564) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876069) (lf 1062926485121531916) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9003074085033454960744) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 981877083783659560) (lf 1319055) (lf 1319055)) (node (lf 35738222010417) (lf 1004406082942500914) (lf 35738222010417) (lf 35738222010417)) (node (lf 13429788193594314407980) (lf 8707709960891962720276) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227973))) (node (node (node (lf 1122437) (lf 100065222246416) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 1080969471201902644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280788394124) (lf 7674476113383164837896) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 2023543) (lf 936849882931986480) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 119857237147676) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 1044940126038065160) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 8560136001704948105224) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104127525053) (lf 8707908139066776682552) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1946378251) (lf 2031830) (lf 1946378251) (lf 1946378251)) (node (lf 103916399583387) (lf 1004410480183771174) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876165) (lf 7305793435686459179020) (lf 1876165) (lf 1876165)) (lf 3391773)) (node (node (lf 270365) (lf 819750793317302316) (lf 270365) (lf 270365)) (node (lf 1630403) (lf 882810542942093372) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 8707908119275567382548) (lf 16175194343) (lf 16175194343)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 756683905725431824) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 981901279884951616) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191291231262545068174) (lf 6567788562548890320904) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303956283625) (lf 990899676335603760) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 82209907429036952849072136) (lf 12482723884) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64325524332597) (lf 1004406080392364044) (lf 64325524332597) (lf 64325524332597)) (node (lf 6241869853) (lf 8560280116893024223240) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 8707800054874742849596) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 783712100559470620) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 909832139498405930) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282160193960349040680) (lf 6936723450620822208532) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3391789)) (node (node (lf 1867908) (lf 116560715268140) (lf 1867908) (lf 1867908)) (node (lf 4765294601) (lf 1004418178778546244) (lf 4765294601) (lf 4765294601)) (node (lf 111225898279995991998988336) (lf 7674692302657953431590) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3309929))) (node (node (node (lf 1138699) (lf 7084333429808762830864) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 1135026967092887642) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178595473) (lf 8707628889501600137224) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980599027) (lf 1099005860212703280) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 12482723892) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 1099000914021089292) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337443753263136) (lf 8560036924712169029644) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 1056881) (lf 9002947964452679057476) (lf 1056881) (lf 1056881))) (node (node (lf 121508719730837) (lf 8855301932278463594524) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 111063492804656) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742763) (lf 6936804515414115024916) (lf 7315742763) (lf 7315742763)) (lf 3178809)) (node (node (lf 1035923583082487942) (lf 136354072313900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 860169) (lf 1099000917913403462) (lf 860169) (lf 860169)) (node (lf 7852679251) (lf 846770192460939306) (lf 7852679251) (lf 7852679251)) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 116558701813788) (lf 1204363) (lf 1204363)) (node (lf 128105521160359) (lf 1117024660661076014) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906463885) (lf 1099000919389798492) (lf 15906463885) (lf 15906463885)) (node (lf 139104933028083) (lf 8707800044979138199594) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652997286160605188) (lf 1117005966949859344) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 62126769446957) (lf 1004406080123928584) (lf 62126769446957) (lf 62126769446957)) (node (lf 134705007206597) (lf 7305739390291907379208) (lf 134705007206597) (lf 134705007206597)) (node (lf 139105067245757) (lf 7305793459875714990136) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 116558232961156) (lf 131954281152576) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475176) (lf 1062972117538930708) (lf 136351858475176) (lf 136351858475176)) (node (lf 7852630117) (lf 6936804511016068513804) (lf 7852630117) (lf 7852630117)) (lf 3195149)) (node (node (lf 1269903) (lf 783718697629237288) (lf 1269903) (lf 1269903)) (node (lf 106115557171361) (lf 1004423675128807474) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175177963) (lf 8117450179329202356244) (lf 16175177963) (lf 16175177963)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 131951059927056) (lf 13221601413) (lf 13221601413)) (node (lf 129204361715851) (lf 131955623329844) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 6124985639985762959368) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 1098979471933243440) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 11274649640) (lf 11745222795) (lf 11745222795)) (node (lf 102266796662930) (lf 1099000913752653832) (lf 102266796662930) (lf 102266796662930)) (node (lf 1794139) (lf 7674728314962298044424) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 7453367414664683094076) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107389979) (lf 138554572243056) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 1044957720237375526) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040927463) (lf 8707745985290935238668) (lf 16040927463) (lf 16040927463)) (lf 3359007)) (node (node (lf 10805813393) (lf 1080959575597105196) (lf 10805813393) (lf 10805813393)) (node (lf 1459221259480481796) (lf 1004418178241675324) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 8560054953404329705510) (lf 16040943791) (lf 16040943791)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 1116985076228620304) (lf 13356032135) (lf 13356032135)) (node (lf 11068316686594672508940) (lf 9298140903429819285568) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1712209) (lf 7453232278088559411208) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284712) (lf 936857579513495600) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88520417976457) (lf 1753132) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 1004411577950584844) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 9003056017858387312648) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 9003002003250161090620) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 837755296490618908) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977645) (lf 1044957720505810986) (lf 35738221977645) (lf 35738221977645)) (node (lf 136905372803301) (lf 6936741465019331723284) (lf 136905372803301) (lf 136905372803301)) (lf 3408175)) (node (node (lf 88859811084653856798556166) (lf 927847081589604396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 860231) (lf 1062972120760156228) (lf 860231) (lf 860231)) (node (lf 132507192107217) (lf 9002857875967457067046) (lf 132507192107217) (lf 132507192107217)) (lf 3309933))) (node (node (node (lf 9597722763) (lf 864770297587728400) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 9298239996915272777818) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953392339) (lf 882780298319101960) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315739) (lf 8560118010396182773810) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 1753140) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1004396185324437524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 6936741460621285212172) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 8707908145663846449220) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615939732) (lf 117661972529180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1135012671898730652) (lf 115461539381296) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726091) (lf 7748461254658811691028) (lf 15906726091) (lf 15906726091)) (lf 3440955)) (node (node (lf 31339370061863) (lf 138555109113900) (lf 31339370061863) (lf 31339370061863)) (node (lf 12175328519691862294538) (lf 1004423676739420234) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846332147) (lf 1044928579018031146) (lf 16846332147) (lf 16846332147)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 31339370061833) (lf 1080959575597154350) (lf 31339370061833) (lf 31339370061833)) (node (lf 14698504331) (lf 990906280049344592) (lf 14698504331) (lf 14698504331)) (node (lf 16846315731) (lf 7453331375972059414570) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 8855256889685120040976) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 1004384089891045384) (lf 62125695688749) (lf 62125695688749)) (node (lf 120410953375891) (lf 990866690986606600) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298289549712696230074) (lf 8707709977384637136946) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 113261912113206) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 860288693830090772) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990885) (lf 801717702841729036) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 8707908146763358076998) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 270359) (lf 9298239962830412316700) (lf 270359) (lf 270359)) (node (lf 516151) (lf 129755190755376) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 7231970434992514236436) (lf 16846250155) (lf 16846250155)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 131955623329827) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160329) (lf 117659958427700) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832771213) (lf 6124949611188743929864) (lf 14832771213) (lf 14832771213)) (node (lf 136905641205973) (lf 936846584397054000) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731940485) (lf 1135023663994601488) (lf 9731940485) (lf 9731940485)) (node (lf 62126769446929) (lf 909832137216704520) (lf 62126769446929) (lf 62126769446929)) (node (lf 990909030104334484) (lf 9002839845076273135624) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224719037) (lf 8560199078488010473528) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159251) (lf 16644685902) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 860285396503117862) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15638241477) (lf 7231970430594467725324) (lf 15638241477) (lf 15638241477)) (lf 3457297)) (node (node (lf 1826967) (lf 7084369471799921393704) (lf 1826967) (lf 1826967)) (node (lf 9445602264933595545760) (lf 882810542673657912) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16980484325) (lf 9002902902068126203924) (lf 16980484325) (lf 16980484325)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 954848892573417488) (lf 2617319431) (lf 2617319431)) (node (lf 1053944579064422538) (lf 954868686601584698) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405666967755) (lf 7305577260705321746440) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577781975) (lf 1044938474622779440) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 14228455464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286643) (lf 860280996711710732) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675210) (lf 8117459179931387346952) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 9002893916859104002108) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 837755296490553372) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 122606955397162) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 8707800028486463782924) (lf 16040911015) (lf 16040911015)) (lf 3424553)) (node (node (lf 352291) (lf 14227505196) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 1099000917242314812) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974385) (lf 936839987327270950) (lf 1974385) (lf 1974385)) (lf 3539297))) (node (node (node (lf 92918464454791) (lf 864770297587662864) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189349415) (lf 1080980472626806862) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434513) (lf 9002758780282980319240) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153058410180968632) (lf 1062963868517138480) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 7674566190327676371080) (lf 100067235512366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407757334) (lf 1004418175020449804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053717661) (lf 7231790286609372577804) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958111) (lf 8117459212916736180292) (lf 1958111) (lf 1958111))) (node (node (lf 103914386186389) (lf 954863187030097948) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 105015708942384) (lf 68723839311901) (lf 68723839311901)) (node (lf 9150666052579048063144) (lf 936830091722620948) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211569)) (node (node (lf 127005338443943) (lf 1080977167783411756) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436383241) (lf 936857586962661446) (lf 5436383241) (lf 5436383241)) (node (lf 9445818464107210014928) (lf 8707800042780114944038) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3441009)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724719606218145800) (lf 7084387489496965791790) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15906513099) (lf 1062972121565462608) (lf 15906513099) (lf 15906513099)) (node (lf 68727329415221) (lf 8707709972986590625834) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 24740152582149) (lf 954868683783012368) (lf 24740152582149) (lf 24740152582149)) (node (lf 35737416622097) (lf 105012487651336) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206032956583854226) (lf 6789203534629336137736) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329366077) (lf 8707800049377184710706) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1243008891726479364) (lf 138550679928886) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115288719529) (lf 1004410478975811604) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990891) (lf 891789696731316236) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 9003056057440805912656) (lf 3227907) (lf 3227907))) (node (node (lf 10551816850932691550222) (lf 837761893560320040) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1564855) (lf 860288695843356722) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 7748479269057321205780) (lf 68727060930605) (lf 68727060930605)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 9664036880) (lf 4630683653) (lf 4630683653)) (node (lf 32438613270539) (lf 1080966172666970164) (lf 32438613270539) (lf 32438613270539)) (node (lf 15906414733) (lf 6936606350433440595976) (lf 15906414733) (lf 15906414733)) (node (lf 1117027414004498644) (lf 882806686598234160) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3154255887) (lf 10469343260) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 1004418174752014344) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 7674692286165279014920) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527069) (lf 9002947957855609290808) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429905047) (lf 2031828) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 860290894061338662) (lf 103916399648939) (lf 103916399648939)) (node (lf 1941733) (lf 8560136003903971360780) (lf 1941733) (lf 1941733)) (lf 3277077)) (node (node (lf 1318945) (lf 1117024660258422824) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 1062954527768805432) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 9002947938064399990804) (lf 7584210991) (lf 7584210991)) (lf 3227987))) (node (node (node (lf 10134560903) (lf 9297861653864642740240) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898317) (lf 9298239979323086733370) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717255) (lf 9002677715489687502856) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775554793) (lf 909834881834975280) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 44533509398541) (lf 11677319212) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325524299827) (lf 1004400582834143244) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956382669815962) (lf 8560226073697495678984) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 8560199080687033729084) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 1080949679992438812) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311931) (lf 860290894329774122) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870068535266164902) (lf 9003074034455920082956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309867)) (node (node (lf 1867944) (lf 864791188308672556) (lf 1867944) (lf 1867944)) (node (lf 5436399685) (lf 1004413780731969604) (lf 5436399685) (lf 5436399685)) (node (lf 62129454063665) (lf 8560118003799113007142) (lf 62129454063665) (lf 62129454063665)) (lf 3342691))) (node (node (node (lf 92368171745412) (lf 136349105881104) (lf 92368171745412) (lf 92368171745412)) (node (lf 91277957943850287122137102) (lf 119861130461274) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 7231889363602151653384) (lf 7583965201) (lf 7583965201)) (node (lf 8389615707) (lf 1062970465587003440) (lf 8389615707) (lf 8389615707))) (node (node (lf 936836693155217544) (lf 131953073193006) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135802102669491) (lf 1062954524816015372) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 9002677717688710758412) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 8117504248913009967172) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638221) (lf 1116994972638724124) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570745373) (lf 107764957872176) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117024664621449384) (lf 1098959680723877908) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424565)) (node (node (lf 127005875364007) (lf 131955623329836) (lf 127005875364007) (lf 127005875364007)) (node (lf 860241) (lf 1044943978019749958) (lf 860241) (lf 860241)) (node (lf 1153054011731804368) (lf 9003056034351061729318) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 2031651) (lf 1597573) (lf 1597573)) (node (lf 11342766217) (lf 9298023799943902789678) (lf 11342766217) (lf 11342766217)) (node (lf 13624713357) (lf 1099000918718709842) (lf 13624713357) (lf 13624713357)) (node (lf 1675403390463279156) (lf 8560172049193664806954) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 9887652990688889487364) (lf 9298023783451228373008) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055115281) (lf 860288693024784392) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510330785941) (lf 9002812823478508863496) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792889672121417788) (lf 7674692312553558081592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 117108525670533) (lf 138550948364346) (lf 117108525670533) (lf 117108525670533)) (node (lf 105565532897448) (lf 1004418175557320724) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315726437) (lf 1098955282677366796) (lf 7315726437) (lf 7315726437)) (lf 3326211)) (node (node (lf 1564833) (lf 1080956277062205480) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 882810542271004722) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788191944845590572) (lf 9002857866071852417044) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3260741))) (node (node (node (lf 13221568645) (lf 105562780467216) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 1135012667535654964) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062963874826322060) (lf 8117197971152999383048) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7986896951) (lf 990893079265738800) (lf 7986896951) (lf 7986896951))) (node (node (lf 9731956871) (lf 131951865233436) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 1044957718224109576) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553951382) (lf 8707709954294892953608) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345131228) (lf 9003056044246666379320) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959660571) (lf 16644784218) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393259) (lf 1004411579695415334) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892455) (lf 7674728317161321299980) (lf 1892455) (lf 1892455)) (lf 3473693)) (node (node (lf 4362346513) (lf 837765192095219756) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 1004410481660166204) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 9003056024455457079316) (lf 16175194319) (lf 16175194319)) (lf 3539291))) (node (node (node (lf 13355835527) (lf 6715371526736136437776) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 1080980471687282752) (lf 59927477755949) (lf 59927477755949)) (node (lf 8781650092566125297806) (lf 6789149491433807593480) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303956283577) (lf 1044942872669356080) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 79724190736521) (lf 12885426220) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 882810539720867852) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389369885) (lf 8707854069482969071624) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 9002947960054632546364) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 6862972507520915324956) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 936853737262678058) (lf 33539064438813) (lf 33539064438813)) (node (lf 136905372803303) (lf 8560036929110215540756) (lf 136905372803303) (lf 136905372803303)) (lf 3440941)) (node (node (lf 1368103) (lf 1080966172666970156) (lf 1368103) (lf 1368103)) (node (lf 663623) (lf 1004423676336767044) (lf 663623) (lf 663623)) (node (lf 111225898279995991730552880) (lf 8117414160427787976742) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3178861))) (node (node (node (lf 2885787659) (lf 8855220860888101011472) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 136355549708400) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948497) (lf 801715503818473480) (lf 16174948497) (lf 16174948497)) (node (lf 16980599019) (lf 1099008059235991600) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 12885426228) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 860278798225293332) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 8707610877302113878028) (lf 876645) (lf 876645)) (node (lf 8657969217) (lf 8560280149878373056580) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730829) (lf 9298023790048298139676) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 122609103093808) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181262891) (lf 7231952420594004721684) (lf 7181262891) (lf 7181262891)) (lf 3309881)) (node (node (lf 1035927981128999046) (lf 1135026961187029036) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1663051) (lf 936859785985917002) (lf 1663051) (lf 1663051)) (node (lf 7852679219) (lf 882798990016774186) (lf 7852679219) (lf 7852679219)) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 116558702075932) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 9298239972726016966702) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832771269) (lf 1062977068226936936) (lf 14832771269) (lf 14832771269)) (node (lf 136905641320661) (lf 8707908131370195288106) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 86321394720907) (lf 9298086833846011674640) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695672337) (lf 882810539452432392) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 7453313342881852227592) (lf 121510330671253) (lf 121510330671253)) (node (lf 139105067180253) (lf 7674728341350577111096) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 954848892909928580) (lf 16644571200) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1116998273120780456) (lf 1099000914557960212) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7315693637) (lf 7231952416195958210572) (lf 7315693637) (lf 7315693637)) (lf 3244301)) (node (node (lf 1564827) (lf 6715398561528040243240) (lf 1564827) (lf 1564827)) (node (lf 141300197728441) (lf 1044940128856637490) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980484331) (lf 8560172037099036901396) (lf 16980484331) (lf 16980484331)) (lf 3244363))) (node (node (node (lf 1220741) (lf 16644177936) (lf 1220741) (lf 1220741)) (node (lf 102266259726474) (lf 138552693194804) (lf 102266259726474) (lf 102266259726474)) (node (lf 44535523139655) (lf 666607514862911496) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130775) (lf 882808885621522480) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 95668786282536) (lf 13892706443) (lf 13892706443)) (node (lf 133053390700723) (lf 860268902083624972) (lf 133053390700723) (lf 133053390700723)) (node (lf 51133398278219) (lf 8117450172732132589576) (lf 51133398278219) (lf 51133398278219)) (node (lf 9335178535360133824700) (lf 7674728343549600366652) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537361555) (lf 16913465468) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 1062954526560845862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577798375) (lf 8560181039900245147660) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 12953329821) (lf 136351119163436) (lf 12953329821) (lf 12953329821)) (node (lf 1026937276495052932) (lf 1004423675799896124) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911055) (lf 801731996492890150) (lf 16040911055) (lf 16040911055)) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 9297915697060171284496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532865974057410602) (lf 1117024661869035584) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 663631) (lf 7674593206973476683784) (lf 663631) (lf 663631)) (node (lf 9445854497302812360888) (lf 990900775847247920) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 114908697043081) (lf 16107044908) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 909832137485139980) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 9003074032256896827400) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 8707908141265799938108) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 864776894657495068) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 1062954526829281322) (lf 35738221977629) (lf 35738221977629)) (node (lf 132506789388457) (lf 801722100888240148) (lf 132506789388457) (lf 132506789388457)) (lf 3440943)) (node (node (lf 88859811120682653817520134) (lf 116561117970476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581641) (lf 1098986074036666436) (lf 581641) (lf 581641)) (node (lf 132507192074449) (lf 7674728331454972461094) (lf 132507192074449) (lf 132507192074449)) (lf 3342701))) (node (node (node (lf 10403029131) (lf 116557896646672) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664227982) (lf 1135043461646352496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092925651) (lf 891787497708060680) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315707) (lf 8707691962986127622194) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 16107044916) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 105013292957716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 7231889365801174908940) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 9003056050843736145988) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615939724) (lf 981901277469032476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138551150198940) (lf 122609640030256) (lf 138551150198940) (lf 138551150198940)) (node (lf 15906726059) (lf 8117396136133673811988) (lf 15906726059) (lf 15906726059)) (lf 3473723)) (node (node (lf 26940786663433) (lf 819750793317351470) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698537163) (lf 1044946177043005514) (lf 14698537163) (lf 14698537163)) (node (lf 16443662547) (lf 1062942977795948586) (lf 16443662547) (lf 16443662547)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p28902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12d627784b4874b0e2c1d243a787160e9a1d1c38b07453cbe2db8f2e899f13b426744cb89da132a264c4ed0991133627684cca0670ed481950458a5e3ee280ac3b92029410e2998fc29fa306fc7e84f6589de3d927b9c38f1ee541060548fd284fb07c40fb854704f901ae05c806aa07f143431547478ff21d1a3b8c7f90ee140f62dc85e8a07707c40f9801120551fd63cc87f48e8b3ed43a25039837e0ea281bc7310fe940d62a585430cbd16862cd85a10a2540ce02e854d079940c606080bd004135a66b48e4502aa3442817c2970532224a246c3b9091940b61c880b91eb940ae28181d0a053150c7dd801103ed1cee3c7873aa04f409c428829d10b5409e14d82a7132d409633d833e877f00dc1df50238a8615aa624c5b50b66144a61bccb5187205546254c25a04630dc0ac815b184930de6248155186d159e2a18566a047310c61781571965408636886d90d6d123630581090919407e1db85890a250d061c68340a03b00d4028806a8ea31e143a8501b921a2334184891ea03303fc247501780a207da80ac4ed09de1222809c54b0a8e1baa159c1c90565404633d8340a01f15d40e382511f053e5637e8f94a01b1bfc1d3500b87721232804c55d0b723f1a803c3b50a820f22802c54303e5400e057826e86870e341a15001871a19ec1a14fff828605fa7fec5890112091213fc39104fd3fb61c581bf0745345629981d499fb3fb47fa4cf999f2341467e824d1a61341678b82491a0933e667c8d0b04a23452707c2551c1d08ce0e3807704653fee42988590522216a7fcc27b1fef17042de85129feb071c03b82368e93094c3a44ff3917220fc04888e09fe3085417e81f89fdf1024223843a9fdb3d1c38d4feb9e5224027f4c03f02313f9e36c86cf0cc933d610581ff19e93f966328c8b0402336a7f1cdc5040a395a7f0c38d0bfa18041a24fdf805a3f7628f83bc8e93147c2ba83ad038e01dc01682370e920ef23ccc7b90f311d3629a874c9fb714cc31547318f721cc27ecc03b03993f5e01d81d49e6314ac358862a8f970eb40ab8f691f1a1d6e3cd87338f0a1cca3a6c04303a11cf6285850d0d0d1c9e2a68f30831f1bfc35e412588de06e437a85af071202bc19187bb0f82203c3f5873d0eb6203439387e91faa09bc06980d50baa175c115853b008e01dc01285750a2e08dc3a7874d0f721fdc38987cb0e86003c28081df024a18dc0c786cd026619a41a14fd58b5e0e2414980af04d93f4e05c80ea9fa30ddc7e7c6ff07513f362d7858f0ba93f2e37a846f09e93f260e083a88fa314743e84fc79f5a1bec3754fc5876a13c427783cc8cb7194c32d86ea8ed701ec11a40ef8ff61daa074c0ef032a03a27e1c03f03a53f0614682a310e93efe05d80e69f7b042424842e5870e0b927ddc52903a13ee601d81d09f6f13bc79c8021027e06b27dac80f0eb53ece0cb81a901cd3ec63de8faf90061cd27a6cf4d0f493eb633b86750a253eae0e080b901d90eae1c5870306220eaa7d4c38b07553e9e0c580d29f4b04e42614fa38b5e0a342eb445789e2031422b4fa18cfa120c2654f9d83763e747cfc4f50f161f0e3e287c29f3b06ec1cd4f9b870e07642d7826f031a0b9a7ccc03901f6008209ec673027a0caa7cbc38d0d063e562d986ea9f2713b41c686850dd53e46305810905813e3e05c81c101c9060e2fd85130c7a18ba0c0c1810322060a7c1c5011f06165a7c6c2d101e6044a38cc7fd0e313e2e2dc85ec8ccf19ec37546638cce1b443314f898dfa1ada7c3c68d0b2d3e16284850307913e0e3eb87fb0f913e062e585929eff15cc2c94f7d8d1e16527bdc03500d93de6056816502d606b27bbc33503593dd639f87d69edf1e543edc7f70fb503760b780dd01591d267b787489ee7192c09782fc9ee3141c19782c29edf1fec3c84f6d8032004c0364f6b81be01b27b4c521005e0ef27b3c5e10bb61baa7b2c64b025e12da397c7e10e5d1e763ce87fb0e353d8e32786550dd53d8623885b70bd93d7e0ca819304fe1b8417f4f5d8b7209fa090c529039d046e0908015023501ce04080ac80e301cc00880709eb70bc42ccc05903ed16562cc84f70b2917c607d81188bd717ac36985f09eb315cc2cb4f578a2617142fe86ea81f703ec07c81ac9eab08540e644578b86115a7a9c39104f91b0627885c308b51afe35f86cf0d813d4627884569e9f14a42998efe9e9b203c3f14f4b8ff61e727a4c005000214ec0ee4f478ff61d223e8c68f0b2d1ec6056801d02311c4638887b08e1b1c343e84f458a6a07527a1c79d0ff61f5a3a0c7fd0e811e8629485350a5e3bf213cc39104f11c5638a87a08e7f1fec39f4f4187660efa79fc7f70e993cf63e08f3b8fd61c9a79cc129025a008279bc12b024e00821d4c38b07513cd633c814509953cce057828f01a93cc602e81f69e5f13b423883ff08ad3cb61b881bf07510e661c183989e5703f4160463380ce01a4010462d8c66141c3164f29923e0c144864e0f84b2092c7074ed78b9e173475a4e9181fa3a0e30082c09cf73a0c7488e7b059e3aba748c2d5058e3a42741ce831d2e0b2c76b4f27832a06740bf4f2587de3b0a791c50d057207e2790c6d70d9e050c1a04f1f81fa008428882c29e3b3c742e685c91c8d3c7672485cf1dbd3c6e02a805903593c6601c811e9e2f096c12b825119f1) (ReplayFast.packedGroup 6 0xbfa7d3cfa711713d364bd84cd016216b41fb8f4ca21711f47b251098a9a01741e5510787ea175a824c0c52091441604b906f8e461e6a7d3c6f108ba06d426b90b30f7a3ebc3e787c11e761f848828fa71156163c8374fa781223e9a882c45d036a42cc3e08f3b0f7a3ebc26b886f1fe63e9a881c0af0b5e03541c485d7220301840eb8551045143fe0548fbea19b0e3486650fd80663f7401050fb833a03b282ec1bb20b943e607e811ca1ef1414287862ea1eb090c11f8589211d43ce2948fd6a1e300d4877c52f03a943b605880d2a1d716b40588fcca1d314147eb50e789ca18b2872c52f0b51438e29482231f8543863828fc8a1bf04fc0a08632814b02947db50af826e42ba86ec13f02820082857c35b215d3f3e0e08fcea1b70bd41604f4d8baa3d3422050d98286400286bc13f022a05f285fc5af015e1eac3d2872b0eca1f8c7ea90bf01a543562cb90d38e461f7a868c2192085433e32186ea8b6316c422050cd8cfe0d04302c6050dd5432e0df90c98e0a0ea2863c5b104d9431635f90c3807e3452860c5330082075285fc2530ba942f601f81d4a17740a421c47178da609fa38ac7150e2d42e6016809aa16f014c03650b5815e16bc7e646f386ce1bcc1cc50b389ae1bc427a4fa38f821f8479d87bb1f6a0a9405785af1f460e2410280d4824b0a4c09250b18db60d0a857c671065942b62bf8240a157088407450a98e0a17ba853c1e305fe068c7ae50a58cf241f60a2907ca1471b3c36984cd09963ff424290311ea54286055811702f5400e37a90031f95427e38687d88e4b0244392509d84f209fc2de82448e4b0a7c057822d01a63f547da8724a13711f4326509989ae418a84bc685099d418e0da846f053e02447e590630f82062c79d80d2a12b11bc153905ca0b716b482d5093802a0b02848c507058141b61cc906d01a50aee33f814705760d12847c14f0999202e39d880aa11b01440fa508b84860d12844c5b701763d84075841d1ea1421e80184f49f4f3e9c0af50858a82114a841c52f039d42060a284cc898719bc261507f8f0a202283ec3ff0999418e0da9062a0f7100c045507987fe115a828c6710fee16bc11687e31f6a1de4828826ca0ef0ffc362c14f0d0a13322ecc6e10971174e2ec86c50ba541d60da84f4a0e706cc838c6f7073141be34b86c90ba941b6394878aa0d702e47a950698df20e62833c03503a541962d386290d6d418e7e58fb102bd41863e18762a0bf02e4825505d8df23e7c1cc505b8162110282cc5a7039d415e3f085d6a0ab04dc0af47ef8f1a1fba829c0351f7541460c5832ca09f13d4826c7c30fd9412e2dc8f52a093170c7a9426f8b6209ba820c543202d40be29981ce8e6f3cec39b5009806a01ba801c6970f9e1ef27fccfcb1e7a03527f8c0a902f53fbe0df8fa89fbb013402781ac8e271c4c38b4fcd81a617547e0c72b0fdd3e761fb8f9b8cde3e927cac0b101a93e3601a81cc9f0f30ac645825318d13de66898e7304a637f27afc7e10ba93cce2dc827a8f071e0c3e34d058212182c1614125871a0492407c3912011203601c8f7890070edc7f748019fe207d23fec3911ff11fee1468f9a8ff3095468247f78dde3f323f9c51d1f0d0e0e1c18f9c8fd706fc82047e9852a40ba3e5c6771f290e261c490028f8b0a947e047b9875a3f723dac02f0f951dae2bb876a8f1f065c7af40dd806203721fdc02f1f190e6e1c1839a84db0e241364237838e08da11ac1c704690e1e0db8f3285cf0e1c17341df838a077a0edc1c503b507760e281dc83c307140f0426f871209ba134c38904d10ca61d783fa85d30e1c17442e3870e0b8a170c38705c10ad61c2832884e30e24138426b871209aa0e4c1c905690e5e1c18396877b0eb41de478d8f1e1e323c1c78f0f051d963c787648e571e3c39547398f8a1ce23d4c7c50f511e163e287b48e531f14394400f8f0a003a391c7850e451c4e3dc87128e431ee439047e18fd61fa23d3c7eb0f4d1d863f587608eb31fac3ac476f8ff21dba3e7c80310011dee401877a8eab200c3aa46cd901e1b323d9c80f0f651e9640787a48ef3203c3bc47c98fc21fca3cfc7f70f3d1da63fb87688e3f1fdc38f47678ffa1d9a280c7fb0a011c263fd87088f5b1fec3d646cd901a1b32280c7c90a011f363e785008e2f1f34280400f8e2e003a389c713001d1c3e387800e8e171c2c00747098e12003a39ac1b509ea1ef44018735026e057440086710d2a1eec407877905a20caa814c409088a10ea193c385064d0cae1c2832a865b0e1419643f9875e0fe21fec3af07f911ee1d8847aa04b086481443bf871a40921d9c3b3077d407610b901ca01b0e2c8065011871a404280cc3b920313f2e0dc8fcaa08f07047e94fbd8c163ef27b4c3ad1ed13e160298f84827b0e1409e4fa189da3e827aec3911eb93cd62708f349e9f14d47a74f55807e3d5213dc39104f5116e278845a898f13b42634409876e102222ac4f108a9114e278845288b313c422c42fb871e0bea17fc38f05fd0c061c7830089130ee42444345871a0d1219fc38d067d0cf61c6833c89230ee4248448b8772122a1e5c3b5079512ee27784ba897313bc25c44b789de12da17cc38f05f10bf61c782fc9e5b0e3479643cd876a0f321e4c3b507910f161da83c4878f0ed41e3448f8772123a259c4ef0965)) (q (ReplayFast.packedGroup 6 0x2cec2f485cb11fd45be0d4819701ca20ca8b6c38d07160dea8b3c5171f012c9e1c6838f05920b5c5935155871a0e2c8aa837b22aa45a45618af7071a065c0cf838b165e05e40aa915316830e341c78b40a2ab2bdc1c6838f22aa2cbc8b38b4185b20b34593cb41164e45ae30082bea2cf45a45618af722aa2cbc0aa8197033e05e41c5916712bd45568b4838d032e067c1c586b522a9459e8b4838d032e067c597916702f225741a58944a2d314bc7eb5167871a0d341b189c2964300fc59090ef167d2c8659090c316820e3c1c68a4d164e1b7c36b838b0b1a459c59786b9059e1a3c51b896514630d34518516796420e341c583789643430c1c7838d149a2c9c01f86df0dae0e441c581d50a0a14bc1208b3f1642459c0ba86b706f5459e2c68b410dbe0e3436b8b2f0d720b3c3479165864a28c28b1c2230bd1458603b809aa2bf007408e515d8a4e3d028abc5250c5d3c660b98f18a2ab05ec1bc515392be25741a78964a2a3020411f42b1856214028a7c54107952cce07f811c86fb1a240a8837c8edb45441c783910716453c8a48b270e9a2ccc8a88b4122a62bdc8ae802f22aa17dc159876d0e6204428aad14905a22c9a8a9cb41071a0e3c1c58a4d007e455c59381d3059614a45958319a2aa0c628a7d153144a26948a789fea2a30e3c1c5831722a10ece29883b2a2bb0e341c780f101e60af45935151a2a20e2c595915b91820c2447b5159871e0e2c18b5157807e074c294890122ab1b5c1c786e507160c5c32f5151871e0e2c8a48b2722a62d041659150a2a74524593838f0716410c57b82c922a30c5c595514f85122c8a8a6c035229714cc0e95149871a0e3c15f82bd0a0e00540e946cd871e0e4402881f0870b0e1433886cca28f1bdc0db82a720d9451638085630bd118163048604a28719c434b51418c4218a47fb513f8b5e11b414985d6a27b06547a845b1816616c289dc6d10dc217a289cc0a9037a05fa89bc14f0d0a132a89ac6fb0c4a1982899c0b5016e0082876c1b908ca43b2898c1c1224b0c54892512f84fe42743698f2ca25b0dbc1ad89d6a257135c0af51298ee21df2893ce6107aa395a892c7031f513e660408f988adf06d42b75123a24227dc26a8952a243134c26b894ca23f163c34c511d89a622ea083c66f1151040e08381030359446e01b806ea23311f425951178e0a445623b8f8aa227157c2f55111871a050c0d6510382860d0a87ac145080a133286dc93f09a624da791cf2321b504fe27290a1027e0082875c6f50b1e19bc269869694d702a4074489d913a22ac2328a6a913b11bc231889ca1cb170c0628458a0f7050405f907aa1b305b407d50bf810242962bf8242a10f090c042808101d541fe1ba90d8a0d306ec834507d89ba429283cc4e90d7941de0a190108fef180431746739306053c87a83428adf04dc33984d5065a1fdc0af456d8ada140c2b750518a0a14bc009840908713cf605881b108ca42cc069cf3d01a5400e37a81b921d507b606081ed04fd3ffe02381de9043170c4104fa783460c027afc58704893d360c4832c8e6b19bc34b44858e6a121448f42f9824e0be23d3c7a70f8104fe09f811502f53c2e157813c9ccf0abc1954485890a24ba526c0fd057927d609784b8890b121441f48a98de2421a3b2c27f03ca07b418e4485927622a42428764899340c413f448589ca11bc26988e1053e163c24283711ffe390c2148e48890b238449b814509ca11bc14f858f090a428478583b707160c3c4fa84c9122927a6526847d0db2132a264c29f08de414447843b787720edc2644485828a139408a84851cce05ec4f484c89e17139485081cc9ccf05142728115090a05ec20884c893eb13b481881ad13ea1b6c2de89830042091402c827893eb3d4c13f8ffd03ca132423e81308ecb1d944544821818a09fa3b2cfa907460dc437781b908de134c3b2829f104127a620e8e669043139440d8915126e41440a288f12142428a3b2c6cf09ca20844fa81451e1641f485090a30f561e944f489bf0e561d943f180b10b5a0a4c881838901aa175c1028998915322a44704f0b90421b3c272814520fa133485090a313d20fdc4df80b10b61293623e84c9096e101c79c498588ae3ff48244983880e0534266497b8036046239bc0d50e6e05724a8c30f1f52213636886d3221d202e405815e8fef1ce43c047358de23e9c39a87f7130a213423781b9149a256c057829312a242fc45484d109a6260c342814f20ee13344bd83f70b61293623786f112a20a7c2c788a909a2134c4c18685029e41e47a648a98b1e0a7c23786f11f96400c3e086c91ebd1fde39a8fa7036a444445588a910f211a485987c10fc229343fb886e949b0a1c43748a99156135c0da86f10d1221bc2c78a4d113a118c85987bd0f9e1a5c334866f115222940a784d9099a3c2c20290e4949b41e422b88a907ee19bc7d2907f0d2d276614989be911700e4056473591721bc448084d713b222ac44584690e69276626b86f112022764526846b0e69276626b89010de211bc39a909913b13e9e7d39113130a213414f8950a22711743788901036a135c85987350f7a1f3c88888ab111621bc2c786970cde22a445284d920ee11e2888d111127544360f1827b04f21b848865111a132238238ac443088214e438a83fca21f078c13f910d8346) (ReplayFast.packedGroup 6 0x2a9e7eb8abe95030e341c782bf0a0e45245408fd715ad2a067eb8a8115a12a8e54d83ed17812a06110822315020fb45754a9f8e7e077254bc39514051f4e3e985210a3a2b5c8b48bda8fa70e341c787d30a3e45ac579916918412a161de85939ede164a444c7991ed11f661c6838f22d51f5602380648fa70ab45ef476d871a0e3c52646cd8aea1fca2f3c079097e0ff221fc01d058907c68ca876d0faa10fc0f88aeb0d9a009455a41f18eda1b343ea843f0eda45bc0f88025233d07c63b687d5087e2a7c540916f15460eec444858d232a1ba40d486d7032e03942f48a8f2076172c5f187d30fb62d4c2b98b5703e110fe3ea91950eda45bc542843f0052461a21fca851112179c8ca81a9032e2f6421180ed087e2e0a2f3ca85111216348ca876d22de1ba40d486d7032e2a9c5e48aa30846179c54b80ed0fb22dca553ca85154d1f663ec8ffa954f1db48b7918d07c20f642118aaa952f06a40cb8bd10a6a03b45bc87d91f712a16366876c91131f543b686cd11122a1454b8a9f953e00a40128ad6953f2a7c0168a80952f1db4366919522de1ba436b8421082a3ecc2f78a97156a46745404a97a32a1db48b7802515c52a165778025157122268ca876d22de2224211842f181a307c1ec8bf091131db43669195111200a40178ab9150a14bc8bb8a9691131db4366919522de2a9a3ead1950eda465c0f887d515b62b7c444902b17b122263b686cd232a1ba40d486d7032e108c21785e7181a03b460f8ab90b9e03444444adf96de10bc5c34adba32a1db48b78adb0d9a45cc5c14adb8faa07c48cb91950eda45bc0d481970d9a1f640768423154f46345ec47d98dd21b5c8ca858d0bd21db4366843f0b961f6444485750ae6462c211841717ee0344553443fa32a2f6421f841717fd1f663b686cd0dd21b5c8ca858d0bd207ec8b785170b96222456d85930fb21c34815842317c62f9c0688aa295b70e441c58ac7850a0a6c509443f8dd21db48b781a907ee116c36b91950b1a17a45ec8bef156a108c60585cd087e034444d47d583e2465c8ca876d22de2d5436687d517de0f7c55a47d58dd21b5c8ca876d0bd206a40cb86cd01ca2b6c3ea85750ae62b1c56f8b4522fa2dd256fc5cb16ad2b1e563917d15bd2d5e3b686cd1112032c0678a9f1556102c5534889842a0e3c1c58893110e46144448881060a2e3a56dc76d22de2fc41f08ab88fab1db43668b5722ea1f543908adb22e22d4e28b876d0b96164c126825922aa2b1a56dc76d0d9a45bc5518b7323362b6c065825923062d4a8bac5170eda1b340fd916f233e2f8c5b985cb04b2164a5f1c5170a720f8454785cb0aa92d5e3b686cd03f645bc3ee87d90e421c348cf8b5722e6145c2e5825917c614e42aa4be38eda45bc5518b53019645f404b807917c52d5e3ec870d0fba1c843b686cd22de01dc129809716ae45ce5b9917187c22a3a5abc51703f6172c06591810aa92d568cb9173232a1db48b786e903521b5c0cb86cd15862d140728b5116b62a345a98ac70196108420a845916ae17bc8b88b54a2e7465c8ca876d22de1b348b98bd917de2ad45c18aeb084210548ba824b00ee302c5ff9183087e15dc38d8f4b065145ce3b686cd0352065c072919522de1ba436b9173084210542f7919f233a0f841f98be6a33f2a041f08adaa2e740ac3b64ae395962b8c0689172a33b06a4374845915462a3c5558aa70b9e033c21f889a9ff703447fd41f183e21db27fdc3910716082c7fd51978eda1b348ca876d22de465c8c3519ba2aa1db281dc38f072207ec81d519985260a9c4745197a32a1db48b783ed07aa2fba8cac76d071e0e4410c9004a32317fc805518f8722233a8c5cb5122fa2f32444c38d071e220444482af110d40ae8b78bc90d9a462a0f8c38f072207c4008902a952f1b3454b918f0a6646440ea5193864a274a8c8c6cd151e455454681a9032e0e441c5803f00762a1454080e5230a092c54982c910c626cc14789c4a31f1b3454b86d7071e1b941c5865f1fd540ae1c78391205607ca8aac38d071e0e441209155047d46365e4918b87c22a7a366c2170d99456e4c5828f132126968ad89a4a313143c3155187956a0f4c5514319871e0e2c18c5185871a0e3c1c882bf057a143400d81f897bf0e341c78bdf22d62e5a8c1c077012d46068b7838f072214dc29c81f900a22a8a8bfc29f1f9945f61c68391048f16240448246a2f715d428051798aee0ca28bbc2151f8545d606580cd16f145ce37486d708ba17bc0d4845915d62b6c56f8acb22e310fc2e7889aa2df0e3c1c8916d8a9a01740fc51558a162d0600c81f8967f01ec2bb83fc967701e404d4b2f871a0e3c084860b05892cae2f784290bd12c9e1c6839122a12c8e0218b218a6a3d0257bc0431e812b0e1c683912159185e08890370c2d2a2623b80ea8edb1ba436b8b2115ee455459f8a89165e2d0459182570eda2cec2f485cb13911db65918b2115ee2a245978b410eda088c595838b072a23da544cb2122aa45b454486df071a1b5c1c58fd706f214cc0bb86b695132c8c8aa8b3f15ee1db437481a90dae065c561825922de2c9c595822104462a240728b3b0bd2032c2e5886ca2df2b0c5919155167e1db437486d707220e2c8b780cb1512089459d85e90b9628d41478a06a2df45545918b3f0eda1ba436b916f044a))) (q (q (ReplayFast.packedGroup 6 0x2f842508a708b2f127c0118b208b272f7424f8b208983128c4a6883b0dce1b5437184c10b2618342cb8b890bd219741f48bdd093e107c53b85cf181d209e0f3827e8b2f30344a6459389461b9c36a8593167a17ba2c9c4a3129a13042c985970856430c5f0459790761094588459390761b540cc86e31712308c250912120862f141d485930b9e303c20f8bdd07da2aec1108bb10cca0e5452c4593971202340d5819914ae0e545d88221157603942c944c1929a128c41d86e70daa16342f484c10b2e127c2508c03171a2f842e5825917dd165e2cb85c90b962dec20f91ac8b2f13bc53845938196228a260c6e70daa16342f4883b0946253426085930b2e2ddc2e589ee8b2f20ec28b8aa90b2e209c415c0411641209e2b983af0dce1b542c685e91076145c1de8bd517ea2dc42fa85cb1f021f5c41385008b2f15cc03c84ed0f361e5439185968b2713044a684a304b2096c5b681751f65130641d84a3129a127c2c984c104b246b22c9c57307d22f3a260c4a3129a127c41d8517155213045fd8b77179e0ec42e585931fbd1306371860d0daa128c4a6865d093e1b9c2c685e910762aa4268808d0356066427883af10562fbc26085c90b9601848158b7a9057145c5ea8bf516e217d47c085cb0fae20ac28044c180f2145c1de8bef0f221e6c3ca85c90b963d2c39187db16fe2d541fe8b5701361f4426080b10e6f06c439b45978fb6026c2cb81510d1213aa8c6c53b008e08140ee512182ea13b4250918c9f67046c4a64be58afe0912588c3ed07a60f945f48c0b15592aa624b848a929b128c4a68aa9161e0f4c41d4aa9883e20ec1ec8b14929b128c41d8b1118162a1c4a683ed161d253620f894c8947128c53dc83b07ea0f745438c0b1621253658a83d91622302c1f98a868947128c4a691af155220ec36a86e30cba467453d84bf07ea0f745578c0b17d52aa641d83f507ba2aa46058be497eb13bc278853b0a722cd659a9033179529ee27784ed14f52ce61ee8bca961b00cc10d806e960b13bc2788b4320662fd257ec4ef09da3fd257bc3ed1565253641d87af87ea1eb61ee8ab30f3f302c5f644f7967240cc5f644a38946430c27b45778afe16a227bcfb3011a06640d084ed16322c4c0bd8b17097e25fc5898b191f662c5c25f808d09da056c58684d714ea1ac421c853115ed128e046883b033206842518b19162605ec03c91b7163a13dc3cf8499161e146c01683bd0f221e6c391809b02b615dc586479f963202340cc81a102f62c5c25f84ed129a056c8908b0d0d6227da27bc4a316322c4c8db8b1d10761eb43c88b19011a06640d0817b236e2c7441d91bd0d6214ac1bf91bb162e13dc582832f15fa092c58044f7897e03dc3d7879f0bce13dc0ea802300860ef458747ad8f5a46f6586825516011eb60468199034205ec5898b190aef1ac43d68f4b06fe46ec58b84bf0bce03dc2bb8b05065e2bf28ddc49907d22c3a8dbc4ef09da46dc58b85ff092246e600a8d14a36f15cc1d785e71e961e447ef8b0f236b14c48cd44a3894646be60691aea36718048d8c0fd058546be0468438a35b0fa45b851ab8a66469a8d4c52b234f00d40ea51a584a6458483787b8a34713a40be470f8e1e1e7c5aa47118ae61ebc388879f0f2e0ff400187b8a34314141224fc580a63f128cfc68d14e9302e27784f11815467624d848aa337010c0ea46cd84a61b3256dcadb0f35465e27684f1232b02242c48408a31b1acc275518b8c020b0a3adc02b01ea0ec43ad8fdea30f006405651859246118c4965181833206848becc0d22d205ea8bbc5331fad45d600981d4983f13bc2768c1ea2e713bc27684f1078a0f1c2858019081145c61978378a2df0c0418d5037a1861ada49cd0370c3122d645a84d509ae24e288ec533223945267d48f28a23b430c0cc81a11fae05ea863c6d509de1b8c32f8934907713bc41d86d520af1b8c3328934a09b02cc863503b8b4a11e2815c0e508f12e16277892896bb10a435b48c9919213d259ec4250bd12ade2d285e88eb71d6c087493388ee17ba476c6f508de3f2c464d04d0bad20ee27788ed1192237441d893305322e1241dc6e70daa17bc27788c908ee01c441d8063156d2bb682b878891db2e1437381ab0daa13bc10a8221167a09fc55b88ed2056099c5768b5d0102429446e85e9050e24ca815c08d035613bc0cc806101ca032c41d501597fe2bb2037c05100dd3fee27784ed0be617d45738ff581fe1242245c4ef09da122a7dec0fd1fd13ece2ff9014891703fc2454c1f87723ef2606c52f2179302e02983c697ff13bc27883d315ba0fb41e3805315051a66378869897ef2604269897e97e31a140a7834297df15cc542c51f150922d688e88b497c71c0433246678dfa199a5efc32304892f4689b840897930cbc1224b73887a2d525abc079012d2d5603c857306512d4e2ba82531fe92bce17581f695df14ec7ff4ae385d60b0256dc73302211da60ee82ab0ed21d0a55fc6f909e911ee16f8bae81ef03dc2fc847a957314ac3184ab5964e2d42553c00d03912a5e2ba859695030d3c4e2472f82261cbc3cb83bc89fb017c01042b389fa0aca444c8890fba165a078c38d071e1f6415f850701e23f5c57947d387220e2c1698a9681e30e341c782bd057e141c2f980f10eda1f4c5408aa71fae2b5c01782d70c2d) (ReplayFast.packedGroup 6 0x34e0dc80d2955f13545574667871a199a7efc02d07793d6628f8f589f9713948504fc589c641927d9c36f21313e0e0dc9094846b094c11a4f818e0a3ea259ec12b16792bc61b18af0959b11cc5664aef840a2bba7b5c4df21e91bce0d986f29e8b06d48594f35875a3f7a3b5c1c70ed5001608580049d2313b479a4c23832206740754c1d86f60e040a183449817005c6244c058a6a3f5a5ffc5cb132d08d603b857504692fee84e823e93eb192c4fa4beb8a7a14fc37544db89b62faa5fac52904512fce040807d1ea51e9e27a87a708852fae23e8bdd828a132a5e7c05b078d2f2e0cd819302f52f1e2c08408977f15e42918512913711ac234845f11352ec62a283c8971b1ba437084ef025a12e45c4c05703592cf60f482fe967306f405b81ac96532ce459e8b3507c22ca259ecb39164a32f41ec8cc096732ce459e4b47844201c259ccb3516722ca259ecb2519752ce659a83f31dc92ca65948ef0966b0f9c59a4b378a76077259ac3ed07aa3c0a594c3f307b63ba2592cb25199e0f4c6624b2587ca0f3c6644b21844a414a18cd0431f8614a418c4b1989e202ec0d64b11876a15347d64b0fa2d217aa582c5bb0a252bde23b87ea81a70a4c057846f01a63f2a1c1c6f907052bd62c786ef0ba92bc614e907295cf02c423385ad08852b86040824495bb1b4c36d86b695b31bec32e4acd837a43fa564c1bf074d2b162d688ec957711dc2f64aaf82722aba0aec1b502b92abe0da815e955308548414aa58bfe1242545c6010c5529ee0188f6a94cf299c23288a2943f0f7429cc53913ef010c7a245398a7227dc1f68a1e944f0dd435d4a1f89de13c459a453998162cdc29c8503129b085c83345398daa1b8c2a88fc5166e289c29c8a7b129a047c50f8b050cbe2a0e16b8900944f3f1459b8051034e1b8c1568a2705fa085c0fb4a279f8a2a0a50fc217229926c600d82c08a7313bc2788a268a6f14ec29c8a1f15162fd429b89b1166e08543a64a8b8a7214ec50f853709de13c41f683c513ee2a0e59b8a7f844201be01a806e94f7302c59b821b00a22bca538c6250701289e5cd90331651287e37185510daa199450cc4ef126927de27784f1154a40cc54549b189de13c41e2494d89de13c45d59033165920ae10d901689830204121449f89da13c40418408823f29ec002c4c1000a05cc08d84c1000a109c24f883b023e20ac5f483e5179520ae27784f1078a20a628190bc823f0f7441d40058982001441d8ac11362430c41d811f15ba14e44158af10a2e20a40ba811a90532bc457a89f71ff62aa457383b10dba1b542778ad50d72403c564919715c215cc4a688291f05253612b8acc823f047c4158af110761b9c0d586d509de066427890331362253457a9043224208841d48acd0bd209fc07285cb14ae228c1478a18929b13c42779033158a26c428b8aa915ce0ec47fd894d0fe2184c4fbc4ed0d121a3c275817515a9253629d81c50a2e287a08fc83b034e1b543718ad3129a0bfc56289f70cbe26c408f4a1f8a02164c2b98ac9232e2b8208fc9f715ea00fc52282df159e03f408f890102ea0b5456a49f789de44847488ad5159e0b1c16f8a269363127c5ff8ad8929b13c4277903315ba2b4c4158af110761b9c36a86e3159a08242f485cb129a085c821865f135d20ae80a842b15b1164e0e3851722f5130636e86d50982164c81b882a929b0f84541482b8b261304002882b1362287c538803f0daa066468a89f707522532538c6e70dba06ac0d081711fae3f647aa827f07020dfc2828507061e3fa4795801d2115287e5748af10d1a430c57a49f7984630743498bc69363430c4d886d503322bd46118c1d0d262f1c0b88fa9070126c636a81991f5225364d8868d0d222bc44a68bc493632ba460d868f177e25360b88380913b03f484890bc9057164c26080050dce1b542f4803f10761b8c68a882b0cbe24fa415c03f1a2a3d5485e81cd0a2a1414283853504422bf44158af717ad20ae0d586e704fe13b444e8c23171a172c415894d143522760d586e704fe13b44d889f71056286c2e585cf15e222742088c0e943713544c349f796e20fb454849b183561b9c13f894d159a2e245b88b2516fe05c405183ad0a7617d45b68243201e2d1a4a6c4ed09e220ac4a691970812020c5788ac90b9609344fd494d8daa066421c889d02e202a42e583a913f622b414d8a60913b300425f8c14905727dc53e82871435164e58c84c1163a164c58f868d0dba1b5435b8005158220ac26a889d01522c7441d86e703561b540cc8b010bd2172c4fd88ad05360a1414b8a61143e26c47d4821504fd227658e883b0dce1b5458085e90b96261a415cb1d10761b9c36a84ed160217a42e58a7c8b2700148bb8ac08983001460691691581001641d80050982103c20a8c0d162a0f9458744c194f61304002859310760fa48b98b388b2f0eb43668f6f1fbd164e860882b093e164c60e840b09e630422c9c82b011a1b8c86086d50cba1b7424f86b710761b9c2f4840b0356066427880eb113a30245bd868d0b9629fa260c83b000a45cc1ee8bf2894716941c0400781fa0462002c4a3129a1304606883b0dce1b542f48025005a008c5548593000a2f545578c0b083e2fac1ec8c04800b165c28b802d000e00142778bcf16e22fd42b985cb04b23e043eb85010bea)) (q (ReplayFast.packedGroup 6 0x30bc067886c8673173c36d86d30a661ae419c88830db61b4c29986b9132e379c100820b05d6414a19fc5f7039303cc0e442eb8a0e141436d8de9067e0d0c175810505810ce629a83e51d8901164c78995008a0ce412c8257049a07ec29a8533042a08844c384270f31261e69383ed185d1e662e585050a2a104467b879919523b1c7608ebd1c0a1a342b980810b22090c3eb82650e7e46323ccc5cb0a0a14541f68cad19a631b42b980810b22090c3eb87dd04ca1cfc3cc8f490f710ce64c78045132a1b6c36985350a66088435c874304aa220c4c384270671261e69e894f87da30ea441c88306d60d941b78963207228d2441ca4106d20d744c3903914c10ce629a82210e86092436d86d30a661ae40e58505053a0a7c1f48ef91e023864348808115c20ce44418a3701c20ea219cc5090a0e1ba437382cf05b23a2c6d083391e5603f418782ed0042046459c889683bb170c5d84045932a077402285cb0ed31b6c36985330d72253a022cc4d008a07720edc4730b8901160fd85050a061b6c36985350a66085411086b903b610340228de31a7a330c77680cb004a01e404b871b0e7e463413283e10b8a112c7754045881a1da41f68c3b199a00b403c8b370f36011439189fb13920db404d4b378a2a3f7a022c7910f361cfc391809705262cdc022804b19962a7e2258bb083b707ec28285030872111c2e28265153e076c69e8cc31df23c04065815b0d2221c477a895283b714ec1f685070a2a3c4461d8cd719be272c1678fdf192a1e44795873f05ba076a626c1dd0db61b4c21384230d7a31342e589fb0d1e1a4c29982211df60fb466c4c4d8db61b4c21386bd03ba141c29982210076253c21184271a560fb466b8cdf13960b641678c4d19e63252695cef91e021a444e582d9059e36847458cf381fa3cac18789e502320a9c0548870953f378c3b4c3ed18c907760ee8a9f0b9607ec36d86d30a6a14cc10a82210d7227ec679840d19ee14ec3b48c2f195232b40168bee8ed3141428180471a56032c436876908e609942e24d2b9a4e34ac0148bee99ef374c1f68c5899e7172c28285030872375c66984470a76011c2e282650ed2032c676c3ed1a4d2a7e29a8cf28e8733b476241dd8db61b4c213842308221af467985cb13f607ec2828533042a08846698dd70a76011c67b8a9f0102090c13281dd0e861f6c1f691670ae63af267bc53b04ce15d40ee8f7522cd33ce762822119db0fb465b4995932a3f6429a85331c3a33cc12b82550ff234f46a78ced1bd23da467b879104021cfc747918d166e30ec0258e0b1a8133ce70e85330a6a34c4100820b1bba096467c8de919e534c628a8e8f1a62172c12c89a319f234cc6938ce504ea3da467987930a761c342aa4d319a623b147718d951c1e3da46f487911bb61cfc7084e8f8a0a140c1328285050e1714239885a9c23463459b8cb700963b34705c44b1f0937a628285031d1d250e4d6836f12852a7e705868d1c2126567ec89951bd21b6c36985330d722a7c100820b20a6172c4fd906d8d1e3e3463350539f1a319254fce1d0db61b4c29986b90a6a265c4cd85cb153e3e347884e1d807e073266bccdf0d22335a54fc9970b9614cc29a85050a0638742069027019600941f688511bc63bb4239853b008e01e42e2809704ca2a7c38d502787da34f270ec3ed1e021a4477c4de9932a14d46f4820104163e3462c4de9932e172c76283ed1bb926567ec89950a0a140c36d86d30a6a14cc7aa8f8d0d7237a41058f110b96379c70e833e9e2330ec66f8cc3189a00b47b4815505b21e6c39987230226003404d4de98da6265c4cd8de9128240e44c88291204e262c77ac0b91db706f40724de986da26324cacfd90db61b4c29986b90a6a14cc4ca85cb132e27ec1058f8d195230bc669802d081a2fbc65649959eaa26541058ddd9f1a32da4cac99b1326377427284d9128226540da81069bbb365469881811db6055c4a04dd79bae1a346ee49b185d626c45794d4785422782669ccb90d1a32ca4c7c98f1a8e334c12b8dd4929f27ec6f389c906c20db44f08f2d129d334e6a390911baa172c4fd868f0a6a14cc1108ef507da334a6f3c9fb13ae42241a7903913c1375629a82211de60fb46684d478a6a088475f83ed195d263e7ec898f1b5a095c12a8d469b5b34b412c8ed4931f263c36d86d31b5a08046f38dd50b9614cc35c8de89b5b265c2e58ed50a663c440e6898d007e0b646d6498f8a0a140c4c78e091d1f09d40fa80190485263e28285030db61b4c70e833f2116263a70ecaf30022073219fc6db067e0d0413a80870485263e28286d320ca263c82988651c3a09d41204865875240e484482a50382210c432835b10e1387670e85cb13f6275c1a789e09c3b3a3c70e832520da275a829c20b1f1a32ba4c7c9971336263c82985cb20723b541a789909bd327ec3478de8a1231b6c369908b8a661ae2844c94f225a27ea836c5cb0546464c74750658a0e140c1758af300360b12704ce0904ae092470e4e099daa093470450539282265c4cd898f0b960d6c76a50378152409c81c89a910b20a7c4c8476581821d92819c2932169405e0db906c900716044015015805e0ef2083c4d3020d3c8e02c8f22a01f1bbc88f500388ce400a7fdc1b5225519ce3428672977f11dc8444b358a7a2efa592cb351649) (ReplayFast.packedGroup 6 0x197250bca1705260a444334a1793720a9c43049fd81520e024d5c5cf0db61b4c4d589ad8d6e109c6ea49ab93ca261e1538870910714a429985031fb20734008803505520e744c381f510be220a4c3c9870a6614a47ec81cd006a0aa47c7899993320a9443749878a0614cc29481cd002200d4154831103ee217c45e48838a0a140c2e2898b0526214405d80e490bf082c7f242a98da61b8404ec65d064101160228883013a0aa4126825704b21b4c28286db0dc214cc29486b90cbe34bc7068081048609d449d825704b234bc1d285cd053a0a7c2c7885f1da6225c06f8bf485530114441809d0da61b6c37085330a521ae432f89f90a661b8436985290cbe0e9428486db055226ac4c389e5072a0a4415389cb189a3adc4e0887106be0b6416789531b0239f488180fd04ea08e43198bf493571b4c29986e10a52197c15483a50d1e3adc1ca89e285530e944fe85330a52173429a82a9054e278a154ced31dc21a3476c84271a5e10347678ec3005a2d5c391879b1e69027629982a88133141428186e9132a039458c80b90b89000e04e80030131266e0299006931f0a6c14b89a890bf0a7414f858f0532217c7e489ac930f266c4d582a31f9227923b4c46513cd0bae175886705462142175c2a5054e2642154c6db0da61ae428385050a6a14a417582210552096412b824d1a5e3b847618cb51c1a02045708d310ed2261c530829b115a21942828ae10db6109c76c84110152286c8478a7c930f095c12c8d2f0d1a3b64213886587ce3b4a3b4c25704b234bc282824d1c1a2b8436d85cd053a0a7c2c78ed3112e109c05484111db225dc26a908f14b90aa636d86d30d720bac11088650ed20aa434789868553219417582210552261e4c3831513f9261e4e589e505220a9c1af8d2b10e2254c05c8843837a02a407242a99e9e0bac110852919ba00a42e68f0f10ca07ec36986931e260aa41d490390382109c6a680cb10850aa666e82a905220a9c59b8d2a8553141428189c506da109c6a680cb013a219c38e84730ece171413282a8928719744fc48658a6a14a476182eb04420ce61f58cb485d714a4175825904ae3f6469742eb9c3a14a429a850505d6263c43283390546337a432cee11d86364c017886513f6265c5f789ef0d1a0a841448ecf1db226f42e1841b1a5e3cd43cd84d90e46102403a809690cb173415382a31286266a175c5290da60ea40e089870672219417581cd006a274c34789ab13f5274e6f781ff19b9261e2948ee10a5214d476186d3075207044e98e0d1bd237640e68fd9006a34bc65a81ff130d274e70e8d931ed21e6c391802f039a3f6401a8d2f196a032c8c149ab93360a94438498f8a5214d428a89e113ca26442e682a512861a4c3478f131e1e3d3c6db8427081a00bc6a68f0916ae1c8c3cd901492873b847618d931da61a340178f691db21e6c213840d0e4634bc5ab8ece910701144d58533131e1b4c1d286db0d72142437486e70a523c5475a82d5072a250c4e28883146e0954124829f050e0d641b78d4b1c3e21f450b8a2b12be020413a81bd04ee050c5fa81ad0682040431949439d6a0e5436983a50db61ae44e982550492352c70f8de91bda07f481b894293a73ad41ca86e10da6197c4f1498f808a26ac4c789d29a631b6c36983a920720c3c0c881c1015a424c1a04cf7817209e24c7c6db0da61ae429481cb1e2a263c12a82491106352c70f829d053e33dc1d49039038201ca67bccf7146e225c1b480a912ed33de1b7836b12be02a443e498f8a52088466d81cb042a141c37486db0dce1b4c3b4898f189a33dc14882a71a5634c413b8b37139621c41af82d9059e254c6da8e93028606f479582ed03592cde1b0836710c62cdc05489449a630d0c0ce82789a5726cc1b089c0931f1b4c1d490390382263c0398d4b019621c4421c84306da218a4c7c195032237b436d86d304f2387c1a18267131e26dc1aa89c099ef271416c82cf1b6a3a4c4f183131e55274e02289ab13a609542948fd91a95274e02289d3135517463e087e10ba1274e36d86d30d7214a470e8f151b6a0b644e4852906720a8c4e98ded03fe3e3466d49d3867214a43698de905d6387c832886513a60c9474949ab8a523b7a022c533135601142a886e10da6197c679c5cb1275337e4e4836113f5334e4368a63851e26f24d5c53319a601142a886e10da6197c36d86b9074a26ac441829d12020dac5314a1794060dac50b4cd985aa24024d5c5510dc21b4c32f83a50a12141c36d8ee31d3208244d581cb12020b2c16b8e871b2a03f48d882c1167a00840a58343047226bc66bca5f050628724d7c29d050e28524d5c9af053a26aa669c0450aa21b843698533199b197c4704c9584ea1712626c98f13b731341b0834913b531364e9835513c92cde7c780b9138a03941b381bd128926560c8819d01c9263e4e589c3069e0d6c4e290391289261e0658850928306f40bc474387a634a219cc6d3133626341b0836d132240e44a04045808a0ce43a185350442263c12b8986931f088429a85cf0ed2261e1f283f319511d0e2e787428f33014c1e447438db61b4c29a853304421ae43a188830ed10ce602283390b9e1b6c36985330d721e6412b89971bce27ec100820b05d641b23ccc79904b214d47ec8f8d130d1e662e7899704163f647c6845d01d2)))) (q (q (q (ReplayFast.packedGroup 6 0xa6c41e4e8f8252123a6d0c19b0601298e0da835720a9298626684c70292402a4dec6f91b41265e5308a1710da298c4f044fd932e263427e89e1051226f2745c36912e9011629780449d0f235c4678e7d8522237a477c8ef050e0a7447448ef923a0a0c4774e11814e3cda705c30511a137be09782fe9a0330a468083e11a0535061ea8d409bcf30ec8138d4a9317352c4c58d3c9b6b336c77e83d51e0d351e36d86d306ea1af2082ce1f18ea0fb470c4099820a02624cbc98d09fa265a405c13910161cd2154c2a919960f4466142a987d60f7c7754163855213320b0c161030a058a4c5c3d31a811fa60ed898b132e21b414589bc85d71fa417589971a8e21b2223c3c9018209e20eec94300ba0772022c447008a379c3698db49bcf011422385330a521b84369865f1bc7247c14e893a9b9f0a7414f888e9b6b34c429486d30dc214cc32f88ab92760a7c41f485d90ba22ac14b88ca90bb0a7c14c885c9107220c12c8d23985a348c1f68d1e813b027414f828710612986530829d053e0a1c43a4d339dae3ab42e58eaa9a333464651820118ad346610581ff1b9d220e4418eb4808b335c0224cdf80fe36d24c7cae106e201ca0edc1db053e0a1c14c88528fd3263c3f4829d053e216266bc2211f19297e26e86b6931b263414e8287053226824d5c14f068926366f189a90506268a4a1c05d03e90cc60ce894304f10aa60a7814506fd076e0ed885b050221da0edc285052e268a04ec83d050a23ba04cc3310585011615480450a5214cc29a84470a0a140c04e82150396297c4d5898d073a0c540ed809901b237bc66f8ac7895a24ba4c6c9ab008a111c29a85330a520aa404e821514be141428181db0a6a14cc294809d042a297c36986e10cba26324d5c045088e14d429985290552027410a8a5f13560e7469949ab808a111c29a85330a520aa404e821514be072c4d58a1b19ad281e51a8283140d26ae07486d30dc219744d54a5f94be11e42e18a61062a28764558285143929865638893050621da52fc50314be0e7418a88ab050a346450e4a5f943622ac14d8a5e813b14a429985350a061b4c37081cd1fb2004404e8a609bc70a541408a1294c3298442d82811bc621da530c285052e378c4d1498f931e1fa442d49af89b211f425242a9808a111c15481cb042a29844d7839d1bce34cc282850303b634cc04c80d90a12141437486e719ee2b8419a8239035a3ce449a4de78a5214d42818287053e21e42e184791a332ca42e18d18935f2984022844705520a7c14e8895135e26360e582150a661b844c642a985320a1c14f81cd00223f6429485350a060aa41ce809910a6378e2e183c91bbb11e459442a98a5214cc1544dd78022461a6e9c42301d936d60b480ac9317262c14682a510c11ec601c87b09a9b233c14688bc9a6714142818dd69a332ec41e2801901822e3484e833504f1262e4288293131533ae225805d079133364178293119d2cde46b8291119d250e19a80872139121619a8244888f237c6668447008a250c6958484928701142238942935b13942564943890a072c11082150a5214cc36986e11286197437089e3052226fc4c6c9ab166d250e36986e10cba26b23d0c8d7054e20ba242c5290a6638740e68fd90022005401a84850f41218e1b982c2890b1214283839d0132266418882c110c6324c66e82d11895218e283850303ee0b0443180cb10a207fc4e98d5705a23732431cd4d19d60b4468c47a1839a00d400a80111fb21b841758317132a02640c981bd06f2378c1808f7119ee13f627e82910546262a27ec991051a26e2242c98d05460a3415289c513663e3c4314447888e172c46f4447808a121466685290a661b4c37089430a5237741108cdb042a1e8428285031bce111c1ce80991bae141428186e90dce03641ea8f0708960f242e2801900b633dc7bb909c888f379c6ee81cb0442085428485050a061b84699899501d202640c98195037a0de45308b370636171418082b7088e112c197808b09f934ce6f385291bba088466d8215039614cc78a87a10a0a140c6da89ab0b8a11cc1f38f0c9357142428286db0dce1b4c37080b91ba634cc4d54db586260f9c28385031e1a038406c88d11bde36d41688e9307aa0b04783801b08960f226f7c6e90dce05c42f84de78a5237746958de69bd3218c15389c49bcf285c2e1847911363c326eec5290a663c5428186d30dc238740e68fd91b6a004401a8d4b19b6032c6ee809d8132070404e4de38a061b6c6f48af306893776428886303fe0b446f68af31d25026604c8ddb834603926ebcfab01da02ec2e24dd587c20fb47754485890a29844fc4dd3817233dc0768ae1065e064c8b74da19f3e0e5a4f3c45f13cd12162428ccc9a67109c35b4d3183823ea2666c6d30a6614a43708ccc91073a8c1f68ca4890b011424288831a570c544704cdf884e3eaa626c47301d91ec60b887b094fb00740564485808a220c11082150dc2121453089ad14fa2cde67b80b901ca0c6c0c981bd22e20c024d6c9e3054e21ba242c0451106072c10a85cf0a66298424289ad14fb26fc14889e293570dec1c0809f135526b628485050db61b9c3698cf701722b8404089ab135a0e024d5c16f22223cdc18d4485910614cc1a389ab0d120e040b7886f054e1212530c52914bb14cc50dc6d30dc2) (ReplayFast.packedGroup 6 0x3c8e0808f22992b160c64a4b378c862cda767c6791d9d37be3258dee928715344a14f6b8d023daa718c37520ed0ede1db90a293d30edc4f4480f8aae203a2a3ce391c5e0f4c71841dd8a8e07728eec0df0bd5476e29e85270ad13c0e7818ee507ba3bc2781c3e907a23c0a8ecc0531761475e1e883e907c63c0a8eac545089e1e628e9cddb05fd474605c80e4a39f151c0f9504f8dea413c2ea45d18dea174427a4c958a8e32526e0cc791c7208146e051cd8a7a46be2948568a2f330ac1f58d0c8b8b151422585c4a0e3109435d47138e2641c2619ce391c5e0fb463c47ef98660f4c61c47138fde46ba03dc07b22f1012e0258712a39710b435b41f58a8e07d28e4c5f50c31471e8e383f107c631f28e3cc8307d639428e1d1c3238b320c73283ed1ca1470e8e183e507e631f28e1cc8907ce395a8e0ca2f204e03b458c912ca24f449c6448c7f07a631f2893d12707c20fb472651bf8dea23228dece9f19420fb4755486590ca32d465483e5195d219643283f307da3afa432c8651d8546ee13a912a94872ec48d9801b091d182e3058a42a1ab15d4129807721aa025a8dbce2f1c620f5463c51ada35a39841e88e56a35b0f741f48e4ca10f32241f58e569e2f160c8434e5d9cba46b472b83cf1cc139767288e5d07a639926facdf504a639226ffc24f1e2e37fa576c6f715da41ca8d9c6e10a8a0ee474d439b8dee0e6a8d7c6f70ba946b61ec83e51c9934fe1ea8d3ea0a71fbc8384e1181423842443c3bf20a64042073c1930346039a3c1cf450f0642ba439c88710e546661a9835512ed28363b08772876b0ed449a4887910e0a9c5064a438212123a443d19914852216018806c90e722144398886a3330a4c5054a0d851e2832439c29110e525b62ed896c9063466441b82911061467607f84a4a32f34148d984a69dab17fc7ed4eaf9d5e35ec16c8e9694933b542e58ed292eb25d42e785cb19a125d666785cd19b5258e4b18a3514920d4c4ba5193890212da458c1bb036a22c219cc33907d20fd4654433986723b0a8c6c4b91269461e4fa8934a2f714947cf51738a4e3e7a81bc01d05853a6e2a283c49bb7064c6ed4e81a06e24ea02fc019002207a479b805e9cf30b347404d759d3635d41688e78a06f247c14888f09e0f23dc458836d12410ed61da8f0692e30d241af836112e128be0c990368577180415d451181fa14424b6c5231f3d144689985110581255e1af834912ad258e4b68963069a28ba4b6c35f069225b287fc6e90db61b9c36990fe9e0b3c141ea8ef6a2e3200c21c515b8c023f6a8a6c07f00fa06b2896c057079144ae2c18242a23f021c0d650ffa02607e26f1cf0d03f128564088de3142a43ee49d828711e1285650a8f08a04f064487d4ef9894a03fc08c42bb9e9212a200fc01f0576312250aca1508ee285402281d51fae01a40744ef58326409a50ac811142a0a1441f4a159bc623c244acef51df121e644a88790536285244ac2850506225287ad17504853c4e0a78f12a16b136489b50b39f52064c17e4d03849a340a850c5830481426600c80c121393e8666b8f8e9e2713647d04de38b7220446f188110b7224ec14c88cd21321b4c69882212132011478950998b7222ac4085095807601ca707ce0f19f11e3e13a878ea1271b6c36986b908621aea848c08d1f1d423e00b8ff6a11701140ea481190223c2447088db008a158c60586e10da6187c32e4c0b98160752408c81111bd33ae2a28ceaa11314f42b4486988d621a283cc50d0a1e1712836c601202141562749054a0cb3ee40e8803501d141562d28adc928f251c4a2834d1385251e1af8349128d04ae17e82fb025607d2829c14b048540de0d180eca04f068c0754ccd88ee03a243ac875105d278e4df89e2966f11fc25b481190222cdc4088ccd11c244c46a6500b8db61b4c83c4fe58af216a27e4c58309813e7e29e85649f0b26ec14889de9eeb0c3c6984ccd90223332582c5bf160925261b68948902316f42e085c3008a1b8446e88111eea236a00bc01703a93dde0f1831304513dd623f83b9896e12cc09683c8876b0ee41da84b29ee30ab41a04f4f9fae03a27a4c3b90c16144a789cfd71f1d3c4618789511e1f078c3c74f0d80220752408c8110a253c2602281ce9e0f3ce425c4999933227e24dfc86f051e26fa77dc01103f13bb62d188be818f031c0d64ee189ba1332434c45f10d13a3e25c8e8f09653b5e0428242917f11dc2f5482d905a0a5414088e8905b22fc14188c4808b3b5c0228ee1105a11dc022482d9dda20b4022882f0b723be64188283106d3bb641680451dda16e477ac29b050a23a2776c0450b7220b443a4ecf89c2420243ac8cf051e235a416c875105a20fa43acecf050a01142dc88f1105b0114416855f10e93bae0df912511c13b3e022882d0abe238443ac5331d79219e7678eeb10ce0a54140887490cf219c14488609dd73b3c428885305062162767cecf052e0a8414589b89d9f456c14d8285134120b602285b91d9e20b414b828110613b8629485ea905b3b3c0228ee110593b8e09783009dc316e414288be9d9f01142dc8ecf11793b5e2d180449d9f20bc14588ce9a9b353414c8287117d35162378d449d8f0c4432f47698ed221b26a2c46310d130d661a8d4507da34da75ec6d30dc20c5432f4eb5850e0a7c43c4e93923a)) (q (ReplayFast.packedGroup 6 0xeac4848f2d122640e41a388fb055e09a4475867107160d64115822f04624124491868b06563c2c0c58189030a04cc09d892b09da166441c804b125a16e47a9827b018207dc047c503039d012e15788130dde163c2d6846f240a3f343f387ed0fc6023c3b787710f520e1416d82e115ce18dc31c86110095166605c8cf71ea606b42e085988d173f44498892f037e4494463870311b63ea418183ab12123cb44899039068e23ec157826911d60d64115904912461dfc3ac87e10d1624b4377858f0b5a48141318af51072023422e8fd28d1724bc47d87031e5a244c0df83ab12120abc7d4830312523f444989125118e236c81c834704d223ac2dc8f5304f6068c393893886b33f44498892f037e4494463870311b63ea418183ab12123cb44899039068e23ec157826911d619c415a877d0f021dfc3b787c30eb20b6c12f868d0b1a1a2c2c7892d241a2bdc22e8839037213d2134c671050207641168269056a1b2c3bf876104d509a61ac8671045a09a40c5818d065a44a4173475d847e021488f426986b208b433882690ebe1d743b8877b1e9a0b9a392ca0d05c506c60d8872493c3156c2b0851293af41bc04a49d1886a47f421d49bf8a3e146c2908f14936b142c2828564936727d44a18dee8f9b190417e47af989217a23d6c38f072226cc15789b48e830b1c51147098196025a21fc02b02aa026a158c74117b62dbc1588259049a2ad456b42b196de0ac45d3843f0e821ba436b87ad0e12463c55d8b6f05622e9c73e843e8e131ba41c8838b142e1ebc8a28cd2887f07c41c6838f07220e2c4dc89cf0e120b7c120823f172e143c21f47af872226fa3d6c6e90dae0e441c584fd1576219a158d2170f5e2dbc3e68291071a0e443d682410a1e0e3c11f801d058a2e5c3a08bdb164e2b5c12c8ffd179a0ebc2b881f1038a1ba436b8bd90bd214ec8b3851713a2275c15887d68f9b1ebc5b7874117b61eb45938ad704b207c40d48197071e0e441c589cf03b226443e685cb142e2f6411380e48f9b0e2c5b7874117b61eb45938ad704b207c43d7838f139e07644c886e90dae458c4f047af87222dbc3a08bdb0f5a2c9c56b8259071e26d41c682410a1e08fc00e82c5172e1f344db47ad8e822f6c5b78b510e1209343d68bb5071e0e444da838d136e1ebc5cb87cd855e26ca3d7c6df071a1b5c1c8838b0fb20dec1bc86b709ce26ea3d6c391071a26dc1c589b90dbe1b5c1a3834f064a27045cb87d90d711d065b7838d07220e2c3a08ac316a21c24124879f937226dc1a489b28e832ed4385c38d032e067c1c58c0d06f60de48b4915c8e1307c41338b508a73477444244f7a14633840ac8d0a801f003c3d7883b24962fb41ed84f6801f30240078bd70a7220ec922879f156517e60e380770e1114e60078bd71642491a007c00f1076492c5f683df09ef2c84559400f801e1eb2025c1c50095003e2118ae90aa2047c0158c1f0842306c28b853708162ff42b98079075e13bc27684f109ee0f845f68539038a0f141e3870b001e143400d87410f9a12445778c1305ba17e41608b9ca49713bc2788982a49310bc2f65247a48a2aca3cfc3d30f3d13de27784f1008e012427b524589de13c41f683d51076260c5f64c1f81ea03cc5ce8c1f1825490e37386d50bd210842f752418e0a17a291fc1931f51187e313861f0a2548f61c885c10dd548ee62485ee930715041e2414d89ba260a0a4c14d029148e60e083a2a46f06547c052358bfa17fc5ee5233829e1a141a0414982920082918c45308aa1b840d184baa12f053c84b467d8cfa1a04289522f8176116285bc5b71f3d14fe29f86430a2500de01b90b6a40700ec056403d807a3d0280cc7012405125e24b9018a45b01f40418f50a11b1bfc1d2423384aa0c941338232a0cf419c281908c937b06ec4de522b8c3a188c5825229871e190437552278b724792912c05d24493c6e2ae85570a25385e31f865e9c273c6c0fc4c6f9c26385c1f08c6ea44b15341e4483380c620ca911c64709713d7e19b8f5ea43316e47ae921904f5488628585050ad5487e1e88c7ea43b181c30186eaa437190c37586070975486605e8244a42f088c09052158bfa17ec375521383620dbc048815ea42314cc318520f8cf60d12906c7011f15482e0db829b06960e62137c0b304dd48262918564a40f18f431d8512a40b16b423385d4a40718fc32e479d96ae1e745aa52018e0634c28ffc6fb0d6d457635a817a9353187456c49a38962016c1e549398c7e12e21fdc52107f617dc49c485b807a4572429c8531346216c14789a8a10f421c1fa83e918f947f62be84089d370f1474d91fb8a921baa4d0cbeb0ac92166110874c90a72164153829110a521664d0829310b137a6884827f0b863a6a552c4ad154a129a6e7c1b7073127266f489c894af143431748a38a821592435c86b14ae0a9c14d89ee90d7223c451829d10d5295e4ef8dcf14ad47e6286912ca3ef140c28585a89503119c8a340578796015c7a849db93b6270c54089ca9cab39541f68c86a3eb15ec2d44461854616b423085d6a3e71b6c36785e8a3e31b6c36791e90bd147be27186bea3db3c7472151eb8aba155c7d651e98ab2157c7d651e7943e20ea8f2c56323c71c042f751e18a8215a28efcf81032a3d72464c6f5036a2322851c15702b6358a83bc5530ba5) (ReplayFast.packedGroup 6 0x58e3df87bb0ee21de419582b5031208ac17081d704f504ce235893f02a23d147d8893f11c222e41b784d701923fcc788870504ba484c5578a63026624dc48a84ed0d0a3e4c497826304d23c4c3268559207a17bc20784d902c509a67888705219243340ca88270c99098e23e90b484bb16e449d85c3124e1b6c2d586f508c6285412e893f04d609a426884d721b622e40a2908122720fdc41f80b108821eac3d2872b0fc643b42ea808d0d2605fc13181bf123d09ae12e893f142a16e449d85c3124e118c37a86db0b560d1c131891f11c22bd42c787ed0fca1f0c3e78f4521d622e449b8371122a450c2688bdd125e11f449a426984ba24fc50a85b91276170c49384630da616ac134904f0b1e2382134c1b5037622e481c891e84bb28542dc893b0b86249c23185ab04d60974134858d209e06e40dd883f1f9e247a134c269117209ac805425d84d61b6c369881b09a2097435d426b84d222e450a834706ee098c48f42698db61b4c40d826909a2135449789371f8a45047fb86b70906131c20a84a484d323840da8a150b7224ec2e1892708c61bd436985ab209e13d43de87c71f5e1e34578891f04d20d1c1b99063122a20fc5318d31011a3e82134c58d0db61b4c35e84e3125d098e2e189270b7224ec23186db0b5606ec82e871304c624fc86d84d7117224bc26d893484c71634268881b15ba09768a0892e82bf3fac4de41398382247c0de88b906c6135c09c905d1e8a0a7414187bb127623c43d9847508ae0fdc7cd83ff126d04e60de88b909ae070448f83630df206bc05d845d1ea20fdc1ff8937027219bc26187b70f661cec3c687ff02be1bcc12c8696842717d407a8616842303ec08e41b1837a05f209dc0b11501034e2dc8ab6809704ec41c80d3118e06c4031804a8363034c7c6404b91b6034c463804b027620e414b88b301223f6461540d381a624b449781b1228a479421482108363236c09d8839102a24bc069892d036223ac142804b116602442b185b71d7a248c79e89310c461874624421191b604ec41c8815125e034c49681b111d60a1402588b3012245148f285a5084a24c426b8d10836344940cc83150ac61c0c1c585b9207a477c2d1859d03ce481c28992150cbd034e46d813b1072012c4598091042623ac7d9846f01a624c40d88210842704ec41c804b1166084c7d98930842724bc381804b11660e2c40a821309a2135449584ed0cf2097435b86230c3a3fdc375863f240e097e2028a6084bb012c459821309aa24ac33c84ed027620e414f8091125e1c0c1c588150b1a167c2d39003240e248c2e186ea842704ec41c804b1166418c1b488fa8423244c26884d506e619cc495420f8e0a0e920c7c67b031d076691289f4827724bc89887030382084c89881d91262236c09d822b038223ac116891306e640041df900d028e0c441608507039d076646d9131118e1c0c09d822b0382083c4968d3120be09a41d5830311d624240ec825d124609bc3af87470422154477681ce84bb07045df420fa262231c47d804b11660db409d822b03820e2c2c7829924020c0c188890904ba201c3ac8263011a083c47580b919ee3e3c028827c841f0764107425d92120c0c46382990b1e1bbc47d804b11660db412f813b045607041c591430d2e1cd448986c70cd224ac276814f068a0ab47c88599212e23ac0ec82e30ee61d8413783ff1245083e2d782990b1e20143ff88070e8e3ed43ac87e1041e09bc1318af500c2248c046845d1f7d08be3828d3084273ea466b818d9fb23e3a09dc13b03820eac497413b809622cc1c58815121208bc49886ff027624b48708d3111f60d1c1b98303122604dc15783270efa1dfc3b88761125213bc10982e505c606340eb902d11d6076446391310462097437586470c86168490b85e884bb16ac50a826c84631a848f84213845e24c437f813b125a34c4181890911f643841b98913055e012c4598137068e0c9c3be8771125213bc3bf87610716205431a892f2262231c13888eb101e16e481e86a10dd504ee117893111b6242402588b3125e44c447d88c706d20c1c14c823102761b2c2a9826b11d63f3c1b98913026e0c9c3be877f0e8e1d64109825d00c24242135c1d904d61d1410842318dfe070447d82af0462244a09dc22f1262012c459813b026e0a04489413b845e24c446d892f2262231c14c8909038223ec183804b11660da41c5835911d602e47e7837312260c9c3be877105ca0b8c09d81d706610d662d781d90e4a09aa140c6ff038208c61b983a8845f236c140892d045e0a64118425f8096135c459422f91f62424140892d045e231c2c7804b11660dbc377830704be1d5c3a987590eaa1dc47da88070fca24bc26b86970d8e1b243fd85d511d611747d587030382335c7d44281845e0a0216dcc8d1cea0fb472d4281918e236c16d87051212070402588b3050223ac0ec8359070a36ec78b90830bd90e168e790050bdd0d6622e8475124641348308f4484e3076417082e3031a1b2c13842db84d208bc140c4770b7202e413f87050bde41047d5426991d60a04118c8c7045f44c4497413b82462e140d6404b837e3f44498892f0e0623ec8928fa907563cb481c88c711b60c0c4848913068e0abc13488eb00960a5c14c883915ee24b2025cfd1126224bc0df9125118e1c0c46d8fa90606))) (q (q (ReplayFast.packedGroup 6 0x326a3b8cc9d07a6328a3b7c3d507da3a923b3c5e3224d1d8622d84788ebf1c042b1865e8eb31b6c35d475787da386a3aac6d90d751d4e65f8cc707a633523a5c4e709551d1e37f8d308e8b138c219415d8172057239dc3ef1dd11ce637b82910bad098e3e1878504c519ae0a1833c8c9b19ac326473589ca1292092c12508de3e8a392c70307491c5636c86cf0cc11bce32f86c38db21ae2131cfa50d86098a365c42901d91a561b886948d930bcc0fb4509837e449200bc509002d1b1e77b8cbf0d330f847734697818a1b0234acf2120711a2e8b481808ce7362c6c884bf1b1d19c618883a48cdf0c4432082fd03260eaa336c5030a1a155c3d7466b86ce0402326c10112e228c231cc471244918de27184aa8c6b20845d8827e8c2f1aa434f86ea8c2311cc20c8f508bab487424741b589ae06d445445d180a6446a2d0c053201116668c583008adf15e42bd86ea818f453406345398b720a0226dc85d1331130e1b1884e89073fdc289857f1ea511f637d866488eb15e42bf906a888314148c443bf9ebe0e7c37542e985d2242a1dbc12905310e1631f919286ef1b84369866486b318743118512865b06547a9432792420d5448842e991fe0c1448e42e786da292a172cf1d14910b8e121823f0b0e0d02170cd150cc50ad679a802d22090abe12b8f7c8557033c0aa80028543138c25642998c7e12da14bc27f1eba0a560228fe484df15fc1374289834609fa141c7c505060a2c1448892850721dc1508a1285031bf42f7427d8096246a138c6d10dc217ba11bc325154e08da137cbe50482021413f426b9a0a3dca134c0b904fd098e0da84d509e909862bf8ae084bb169437e903c84630d1c67c87f91bfd086e40885e8831720bc03188bc8313192c77141879cee345c1298e00830b1d2c3b382aa82c7111491241618a1a141c2b2415d83c609fa0a7c5050a1e18c209cc2a710fd04ce1338234820f12745914101a2a625c48cc896881a7034c49d814f02ba034c49d8101020e3f3c099410784ba02e47a9827f01a624ec1c88139119a0584698810704363e3c5f98f5f14321baa0b0c0d302bf04cc49d415d81a624ec08086ff0265053e41f829f11c1041e1a3825d01723d4c115827f02023f4469883731172240448a8137020d04e614c88e0826b479c90a412389de433a069c0d3123e238414d883f02021bf409140d382021bf406981238b4a4452083c30303ae18d4179890d055e0c9c89482e281a7040437e85a51f16238441f8297119a097408086fd1fa23c4440d8ff3120222e41b480d306e616942f4855f0ab2243448a82af04620e4449784e30d6e188415f8513020e10442c5822b0ade24dc27684c721361baa083cd1b049a33ec7fe89f70871034e37e908d2192065413f821d01a50406080891f020e20fc14d88e0820f040448f8107024624ea083c107117202e40de80a91511041e09a893b08ee041a09ac1010267247c091c29d11c1041e0918193127e040448f836709ae097405c8f53045609fc0dd86f1103604d40f3810701d2023409c8133126e202c2b7858d122a444c11d8513126a2cdc4974139923e0d9c12e80b904fe078c26b815e826b040448f88cd052a2382083c19304ba02e47a9822b04fe206c10f85ef0bd61b442c68107126e04cc3c188e1122a04e411c92250c6624d424384ba8267117c7978926820f135c37881070e6a117c40489270f0a3e7422b4123927e040448f836709ae097405c8f53045609fc0dd86f10722206c09989150472238414e8295127623340f2847701da18cc10f8123126e03ac04685390b1a202a099d0af026e1e0c3c0845d0e7203ac0468ffa824713b40819137212e106c5444101927e09741c8881b026620fc05c81c104fe3d4c09181350cd219c43378915126e08e4276814f035a016408088b91e8a117407580ed00620084081913709b224ba080c059038202e41c8837107460d041788101063a04c410d80a51f1d04d612e80b91ea608ac480827f038224fc470836b02ba04d445c8161100a1ffc3b887790fd611740b181891151058e0eb8187030a0cb448a83711e5a0e8c36a8f210606444415682f505c2243209ac36b04ba02e47a9822b0de2135c7a2869708ba201c0758759011a0982091c133107e24fc3df87bd0ee21f3c09a88b9024623840b0c90104ba02e413f81c1127e1bc41b5815d0d2e134486d892f028a02a47e591391f1e05ec1b88b0d076e34c2091c6690ce224540a1837111c23dc409141358f7a1f3c3dd87790f7e1dc412e8133107e02e47a9822b120224fc37884d7215e0db448a88e102ba1cd434b8937029e04d4091415d8b1a163c88b893a8247097405c827f03ae07041c886c70cde24dc27681ad02460ba4486895105e2233469882990e0a24ea09ac93f04ba04cc41f80b90f762384480836d09ae06d43de87cf1f5e1e9413f81c10de20e4440b881902c61b1c364866f0cd619b449b84ed035a098c0ae8161031604d40468259208e1a6422e84730c2211dc493893b0e2a1742131c1230f7a1f3c3df877103ae0b2416882e7201e243449d82f1045d058e1b687cf1f5e1a5c34a825905a20582099c1b9127e1bc412e88e1053e0a5c49d88cd1e22243423581331172432c0df8371068e3e04480891506060abc338816309ea062626890db125e05147e589e91269) (ReplayFast.packedGroup 6 0x6ac373827f06061b8c0d382ff2242410c36a81991f522c845988b9505be29a48b48a5f084e17b44394a69953a1b540cc83031f5206ac0728ad510e6032c2b1883e8a6f0c0c37181a714d2075c17f8a190a522c8437381ab0daa06640908fd701ca3ea413f8f290ebe265c29b4a69943214a409090bd04322d0c16b8af89433479c50c86e306061b5432f81a703ae0bfc5344a19823e0b24299883b03ae0c0c50c81d513ee00d45cc83ed152929ce160801503a929be1f4883a94d306648a44a65a2ee2b3a50cc6e3034e0bfc4f5c60101ef46e4160400581ee001436a84ef20ad1456079851489db14a485e44bf89de13c42a083cc81ef001453286d50dc627ac50c86610ac603dc26884ef09da410c25f4a658daa0014371924b09e22c8450c866114be11e436ec89b0dba0f7c5f44a5f835606648bb80e48a6f13c423c853694ab02a44cb49eb8a4a27aa511c033023127ae07b84d10a0e149c52f493d88464922453c5430ad121261fa883a893f127c5e983d515591c362bf86b10b51127e1e783db1541068630c84ff0fa1001624f8223023e08843868005034203dc26884ac87f70b441fd41a1907606ac0cc84f12486068436e842320551b760d5819909e203b444d8aac8343134436e81ab0daa066427881a1084610bc07686b7113630445bd8c0f0d1a172c49e41a189a206ac2778199034213c40bd80e508f2226c5728b7b02ae032c424470d893e088c00284d103320684276917702f61c3445a479387d22a82386c0f70c4a2862378c51b202914de44d8b7a8a2b3da40178ada897f1d340e980151549127e3a684d109da13c40e781cd1fb24142245c315210503de27784ed01ee135453740f781ee13bc4be40f789a21b7436a8199034213b42788a8102f602a407b8ab30916127c51d8a3910fe134c2328a3f16ba2fe224fc0f71566122c60189eb09a21b9c36e86d505ae2eb48c092170d6e300441d8b770bd21a342e58a78891713440d08199150205ec055849f091314140ea40f789a206840cc8a8102f645dc26881a103322a040bd80ab09de13b424484d103420664540817b0152023424580f7068e1b9c36e86d509da13c48c08fd70d6e14a45348515097e29944508a75016206e43788aaf144629cc9208a548a2b13440d08199150205ec7eb8529107614dc7ec81fb0a2a1b5436e91810d6e30144f580a90916305c60a8bd50d1a3da4453879316fe1c3414f85549567134488e4aaf816216b42c7917e954f13c455349eb89a206840cc8a8102f645dc4f54aa78ac611e24f5ca8113d62c5c26881a1033205ec05486dd0daa13b42788b1f154e2c4c25f8a651142119458a8429163a1adc8cf4aa7950213440d0819902f602a436e86d5083a104435b8a69162927ae26881a103322a040bd80ab09de13b4244c4890e23141c0ea448b89de27aa07bc4ed154e03dc4f984d313d903de0d084d1033205fc0be80ab154e2abc07b86d50916134c51f835d0752296a245c4ed14ea0dac51d40f789162ef45dd8423082210a45db8bb9178a12fc38880f721f22e52557caa709a2068489c8a6989e22abc2698a6908ca229a557c4ed09e222842328a64954f13440cc81a102fa1b7436a90c30d752a261488712950342f42948004946306ec51849578522255a52fc4ad15fa1292509c4e30c4a40823f8c59d0b46144a29ac59f0b4e244211bc5f70a3a1a3c2ba86190fe23d1c0778236896b14d485e421385ae084a005c00b025212d23f1c67914bd1eae31f86608f4b1bd42eb472b837202bc14986f50b5e1eac3d2872b0fc6441c06a44df952e3d0c59f414589be05145094a638a4a18c2530c5230b51292e02d8b8894931bd483a4a31853a1c4a511c29b202d287640d817a942f06f405484e512a205ea2c4c0890b12090a509c1bd1fe1283606180208c8711bc0dc8ff8801712cc4fa864305810006000800b022106161258185046927a62f489e18dc21b4c32f4041808203fc24d811c890715148fd4017802e120a1acc01706b119b600b866c8993005c26449a9802e278230fc0170c3d19f600b867c8a7f005c29f47af802e1eba0a4c0170291266600b923a92e3005c8f840a5802e02924a8c01721b924de00b91e8922b005c8f54911802e481a485c017245522a600b8f1a9127005c7084877802e437a02fc01700bd217600b8b0490a7005c59a484f802e44ca09fc017027d209e00b8f989037005c87e47fd802e1ff240cc0171f8d205e00b8fb68307005c0c14815802e3eb2409c0171ead203e00b8f369017005c79c4633802e18ca010c0170041144e00b851290133ad450e4807802e3d8c2c3861e900b1a342ca47ff8db617ba15dc5070575098e26a82628e7316bc39c464d87261932308c0bb0c2104d60f881348f7b051c3de46718e0619c23fdc6791dc11fe62908fde8fd7085c83347e78c7626a23f2c01720610aee28682ba8f9f0d248cc45918a3e16423e3c0bb1ea11df637a877c8f8b06547d447bfa41e0de23dec2b706891eee47f858f12051ede2ee85e524291ece237887e8a9f18f42a7478d8f661e341f183d119891ece3c68cbb07ae32f23c6c3df07e20fac77244f789ee35a23c2c35b146d1e066968ed102ae3632141c28310a51dfe3bf8ca907c23b0a3bfc3d507a632d23bec1b908de40ca3bdc29318f11dce74e8ea107c2)) (q (ReplayFast.packedGroup 6 0x85c0264b9b828e3f5c0228bf3007602b45cd8fed05392e6e7eb80450a52140c8b489f7042a0884410897584fe44b45bf41479fae011429489f704d2085c19c803b1fae01145f9826903ca008410a81e3042e095c7eb8505008a41ac5708147247202e45f983910a5245dc8b4803b13ee2dfc6f4880b035a03843318feb173625d25cecb2116ba0fc46d64b9b9d460f9c7564b999d9a09646944b979d8a09646934b95985a347c1ea8d209723065c0d480ec971303b40d491c096ef27dc5bb82591dbe0fa47624b779a5e0fa46934b699a4e092c7024ae596d22d9457283ed16ed2e165c28ec307ba3aea5c2c3d107d23b2a5bfcdb51baa330c1e98cca8eaf31bc5bf875718e12dfe1e983d518e51d0e3a18d2e96f72b9412c8ced1a5d2b965728ede960b244432f432d874628d4196477f8efe2c1475d49819ea2260238bc3a3074a065438b4b77849a38325b8cbfb04860d045b7c50f05812db6706824d1dbd2da665b824d18d92d96702824d1d892d7665b8259185d2bc6578901096732ce4696429f85360a7a03fc07f01592c262e08b0896a331b41258c2e969b27848a24b43853a45147f54b39819e032c6574b3796622c247a98a3509d22cd66068180966306740ca8c0d02f128d629785768d93140c0fb454b8a961b2244bc25504ae33646a7429f853e3a2c51a44c38986225a58ecb1d04ae09546924b2d95f216a214ecb2d053a3a4a596c837053e247258fc1d703e2181417b856f0a252c7668e82591d312c5e0eb81f1035a203c4484b158df61ae2589c0451fad25d62f58975127505f60ce819502f92c3636c86cf0cbd26069128b289117222c1b283631301130e1b284c29117296c1b7897280b3020402c888a912f21141b788968f671ecc51e4b098dc21b4c0228a150af23f941ac865e90370a5c13f86d30db628542e0835920e11f2e02992250c69016604087cb02d6016440d4131826206b2582cecb07da32aa3a1c7431a4d2bf61c882750a862bf2580cec9195e0f5475f4afd8aca2be648886e695ef1a944de4af185de2a82574c9bd0a252b961f68ec495b741e442945598bb6156256bc0531109204e5f186630a5624422acc5590a461784409851295ab11dc83285291dd92b4e34686931c952b3e67e9182958302a45384abd9eda02b2265c149099528d614d829f14692aee36886e10bd9013613f804d11092ad6112874c9567158c44d48058b9a2012557c6e50dae1982556c61f09dd2a9e00e84c8954318141604a9d8b0a1022266c67d09992a660a380208e1300943844a959cba47648e14a919eea0c3c5fa86d11fae474a413c1bd104d1d7e18a85630ebe3af431e863b0fe2451221bd01f0afe10da0a5c239029642c47a94a878a464782540c32f1a0929e62f28ef480ab016402a81ac877f16dc2388f5108ae3b5a178c38b05e60bc41df8a6f810e06b2534c6411d8d292e0d689510a6d00160028a4a890700142414a1d800a28723dbc0050f6d201e0028806818f0014063456f800a15ba2eac0050ba9185e0028616877f00141df4211800a08423aec0050eb92996002923c94bf001490d49a1800a268250fc00522992866002921c937b001490a497b800a3a6a448c0051c25218600292289093001459c483b800a2faa333c0050ccd18160028604906b001486c4827800a444240dc005104d040e00281029033001440d4813800a4332406c0051fb91f2e002880c8f2700143e546eb800a404a32dc0050cb51b9e00288188dc700147b146dd800a3d9a36ac0051f2d17c600288128a6f00142f840fb800a03ea278c0050dd506b600281ac89df2444330449d800a292c1e441ab800a1a6c352859f2026144a0d3c3671379001600284ef11f9066687484c0823f17d42c94005823e212490b8004823f27dc0028cd7242e29bc550400f8a561c32002c49d001e2ecc0028ba505b22c24276811e800b069c24e800517221b9c0d5852903320cbc09081d50432004c13f823e833312740d385291fae2d3424e8ad316422a6437381ab0332048410c8b2d04fe2da40728267049612860658860834f431c007c49d000a2e4430086e3034e13c48f381d705fe03da002c4a1000a003c41d84f1893a2c8454c924b07be2eaa007c49d05a22ecc50f8533234e075c2a8849d15320fb45d482290e99001666b84a1242e13c441d800507ea1e4a002c005020e003a278d21710760b4455e83ed13ee2f8225fc2670b960612250c49d15022c2490b811e893f00444bd449d800a003c29b8a191642127c54884bf16ca18042508b0105a62db43599211093a0fac5b844a1807e128487c44bf893e14dc002800f05920b1c580912116d9127e36a819906063ea450c8b210356069c371849f14be039425f82fd09e22a1c560889101960c1441a44f1834e0c0c37182fd0a6e286459082c914ca2a540658835060a20da25fca190a5212fc10c81ce897f14dc300819914322c840d58a5f01ca069c18186d51f5214a437184f105fe3ca416080150036074c25f8563154e1b7252fd1770a6d2246543819906061b547d481ab09de2b0407280cb1121127e36a819906063ea429b8a191642001400781ab007e128487c8a5f058e0e5454a849f01ca2b3c065888e893f2c8401f8005001e128487c842d1e32006c21384bf093e2e6a52fc03f21a2001400784a121f2) (q (ReplayFast.packedGroup 6 0x10846068391062a2b1c3db8f3084af030412e80c1009a095c2dc8391228a1c04297857f122213c419b837a84af03040268289207a0dec197823b04ae08a4426804d06f608e44fb903d0da217ac238862da44a18b47f588828c5b00ec1da4289818201342978c0d0afe27dc1c0837b065e095c11481e704e6005c144862d0bfe129e27284a6851326b44974257842a0c6c7ae8289034614bc18086d12079030606087e704ae20b444b85091155225e06087e704ae0a74416c7e7017241ac5898eda849b1d5c1268b7e8fcf00d410b908b04f5095e060804d04ae20b411481e70fce44940c881951ea601144f0908f0d823f841bf47e791561d9683586d31a61095e060804d0702095c11481e70d8241ac14e40f79fc203da360ca150b7a130e1ac89e084af01341c080c1042a09ec02287e68183013444b80c106e2095c01a821712e9095e44b80c10a1201341b885591f1e22aa060c76504ae08a426180b901823dea12bc8970eca27dc026821703ce095c84a8a030a6607540098f5f04ea09cc1c888ab0e0613c44de89110c7e407c88486c108f210da501c8970eca085c12b86631155095e13a8273009a48047c781c100763f5c5f9850504ae24d2404cffd08711d9644b804d07220c5450a821504fe02f47af82690eca20841cf8cd713ee20224c5c463113125d60ea8505008a2a9c12242899eee199c50a82890601225e14e804d0172130c44b897506ea3b6c2acc5591fad25d644b80b909860e440268379047625d40e5898b0452079c13a8af901a5262e05c821504fe1f9e50a87e7211d25d60ea8533008a09a410a866301a5253e4058934912f02e444b84c3806a085c26181d4912f02e4026887d90860e02356c6ad09e121162718438905b085418a8a1504f5206e51a837317c920266ee874389060f221eac7431b3e312c1ea8da48e871d0c1f683d3188d1d0e62283e11b31199e32486450a25194637d865114ca0d622c2c58509e1195e30e83808ab3141457044758ca2195c278433584de09ea196c6b507010a6e1c8857f04ea2cb209ac1351e61095e1c8824510160412098c83502da059c0984249866a021c5f24105866a06b2035c6a10d5613c2026c04d020a01ac12485291f763ee40098e0f2256090c11f850b0b0e48841c685690cb6083c4164249809a3e340358105009a1d341248ae5053613042828fb880d70134090804d08ea01ac12b8105065911d6026806f04ae0414026832d8e9a3f6414d4257809a11d412b806b806a074402284c904fe006c035425788ea208412b8105009a1d341968b7f1f72140c022912d04fd130e022827e88eb01340378249820a01343a68fd90659051e580814719560f3c654414787b60f9c75d4105a10601364fb804d020a051c70782490a522c8410c822303aa2c740088013002a44ac121850b0b0e11d45cb8b5d07aa2e745cc9007079611346f78b71032226541d18b4288eb01340a38249164227dc12b82551a7a0fac61d424988ea00d4082804d0442051c70781d50a0a090c1248b1d0a6601145bb825704aa0e5444b8d4f228a0b545038287140511d60a3804d13ee0a6c196c25704aa379a124d2391ed9051e082804d13ee14bc0ea8013006a42940a38b6907d62d420a3c04d020a14bc0ea8013214a00d44fb824904aa30a41f58cfe820b01344fb8105028e2e5c1968529164208640ea8b5d1042004480383d517310cb6082804d13ee051c5cb832d006a085c0ea88210a061e645cc83d30e86096476f429b96f62d720a3c52f03aa004c261821908ea130c29781d50432051c14d44c38a5e075401a832d820a27dc19c41478a5e075401a810513ee088c19c4105809a27dc12b8255028e34f40828529164208640ea8c3b104200448038d40820b095412b804d028e352c08289f7065a08a4410803503aa140c3cc898a865b01340a3825704aa27dc69e8217129d051e29781d50026051c10c832d08eb3ccc7ae857f17ca06742ac432d828e14bc0ea8219020a0a6e38b8035009a0a6c14e429f86b2198214dc0b901d211d440d41478a5e075401a810504aa09240268229028e0a6c82492251a010a6e4fb852f03aa00d469185b9041e08a40f181e700260e442bf8be50a2619fc14d85e509e224447f5429b8a5e075401a822913ee348c10781e3244e3faa0a3c1050a5e075401a822903ce095402689f71612051c14d8b37053e348c1ca884506d221f214dc1e303ce14bc0ea8035072227dc074847508e62cb49128feb1729051e846832c820b095412b804d13ee088c1108de713ee013412b8255044608541108105072214bc0ea8015028e16e47998f5d04de06740ca8b312192199c261829b072216e47ae819d0cce06548648f068ccf1bf45788666828f27dc026825704aa088c10a8221020a208423c889b1869041613480b901d216f440d8de6809b3f5c8b48045009a04140a3897510f245a47eb804d020a01140a38975041e20224bad1450e4a265a0a3cfd70a0a0134260852922d227dc0a38b6d16ca2b941f280df1c11051e12482571c3e38641f283ed1c12037c63a41059fae141402684c10a5245a44fb822115ca092412b8104809b3f5c0228147009a3f5c4fb852906723f5c02281470a52140c8b489f704ae2e6c889847112ea01345fa922516fd25d610a822112e92e6e12b8b9a809b) (ReplayFast.packedGroup 6 0x13403783710eba03a42398145152227dc9128294828b0c7c8988a150716070402a80c71bb6013403783710eba3f44074847301ca27dc14a916d225a08a4281850b0a1a15241cf90bd09e20514343406f818e0c7c0e080e908e6265403781b502ef031c18f838b02ed06d618f80c71bb601341878f7515221b4437f89f7244a0bf41bf832f052901be06380e908e60c7c0e08995071601bc0bbc74d02ee073a037c0c701d211cc18f81c101ca02d405b8ddb0716015402689f700de1bfc1b9875d052a44b43a1850b0d4619e435090ba80df031c18f81c101ca02dc4ca8055009a0dfc0da8d3104521b3c0fc806f0a0614345398344836b01341bf80c701d211cc4fb831f226228540e080e5016a02dc22e8995071601541cf81db03aa0054550824907561d0c3348337049624ec0268347050e172c51081b512b5092e1258d031a95092e12582591c3d092640d91f50689076e4fb80c7063e0e2c0bbc5030a5e12741d540c78a22015418f839d009a076c01d8cdf061e08a40f481eb071609240df8371014630148b48559101e2c5c0638177089a09320bbc31f073a0154288804d049245a40bb8c05037e0e2c01d80a3101e337c21984510f19092618f839d009a015428881db22ee1ab450a803b19be0c3c11481e903d60e2c03992030b82007421484271fae141c124837f05861bfc810923f100109261c582490d9e0e842a5424987163ea40c9824909e20bdc1a246ad8e0629a22e0c51100aa0c7c1ce81db240601f40418fd7008a301418789810451152e50f8f230689144618f81c1073a015402680a10152029c7ec8893061e3dd454881eb0a221bfc0f48b1715320dfa288cd310da21bfc17e837f056e213a1cecc0500aa14440ed831f1fae140c1ce83150a121704114439d80aa01347eb85050982140c8b4803b0a22337c18f838b073a06fc0518177049a152c002849d1016205c228844d08650e7602a804d1fae141426085030a221ec48b481db22ee0c7c1c59203003207e4114839d143e09344d184a9125d17065a0920288a300140d68451018d152e00283ca8a23144406c831f1fb244c405481c122ee00ec1c58537084e2b1a288cfd70a060c7c0e0838b23822ca21d5cb7f04b203da198c1bd02f50c7e02a88ee85df0bdc177822883bb00fc28841358f7a0082098c6a30d5901be8aa819500dd030607080d9035901be76b850b112101560608055026201bc82f807080df0304098805500de04d4038406f818204c402a82eb00de33da09ad06b19ee07043b28a150b820eac415413180aa030409883311e1209ea098c0c100aa077409a831f026104d62a581dd00aa0304175906b19ee04d4554833083bb07742a5c05520923ccc91280c106621d3482282958eae092c07b41dd80aa03040ee8295066209ec13c8a15032a0eac098433180aa4124060922506610a56060908283bb015406082eb20d633dc14a81dd06631d34126431f8dfe01541c8804d0d421ac45348a1504f63d4c278819505e63ea214bc66709e1092636c833305f904c60e781cd0a06011400881f704f501560608f8d02620154026831f052e2854920804d02620c7c14b82491f1e030426d42978e0619bc53483ab052e0cbc0df869d06fd0c7e09882491f1e01540608391009a1b043a6854b0e4e0c7c4108331037e073c364c5030939152e2a580f781ee1fbc1f68d3e863f0c7c38183910e4e20841bf8337039a00443a146c1942a490426d431f86e607340e7801323410a5e38183ab06221e3c4304131818204c414b8070826304c42dc831f03da01542f5804d08e21b0491283c9078e09fc2858189017a2f22360d03d0e02461a18fc0c100aa04c481e870104920c7c80d874d11050a5e0988055117d04c609880c105d602e402a804d052e0dd405484e91ffa3b6c21c911b00a2426214bc04d052e0de22a5c2590e9a2dfa14bc0c105d604c405c804d066e0a5c124854b08e63c2413f82f1244a461a2a5c0c105d60c767c680e885e31bec4304297818204c417580b9062e04d413f8257839a073c00886c8849303047ec41358b821b02098c0c105d602e409880a91f1a3b6a098c3810099015602a80c120b1015651a80550b7242a42388429084a0134382824901820e4409a81bf06e205ec7c08be504de004c00c801d017a489408e8a4b0a960bc40988f5b09e2446439e4135809a28d42d180550e0a03042dc90a9084210942bf839106fe0cdc3f384f10cce0c747c08195052e075c12b8135093e2b1a02ac04d06f608e41c08249018201544bac5a3039d1f9e2dc83910e0224442784055872247dc17580b9037a02a414b80eb01ca01540d681f7084a049c50e42578dd607da07bcd351a760f84618400b9f22002a060c0c101ee095c799904b032a08547c040f78182013407b87e7207a1bf41bd47e781ee030402685a506f518b60ca819d22f903de12b87e701ee030412b8f3303c6412c81e86d10b72451405e9049063627dc31640f78182095c79981e303ce412c0ce9049244a14bc10a8897068a3e4407b800b0cc624d244bc57b105b19fc28941238246191c289425784ae03042dc8035042e1324816828980363dea12ec50f0489095e060804d04ae16e485492410a5e1c141c8847104ba3e048ef8193032a079c91280170f6e297c3af893484bb16e48549241084a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aea14bc38f052d29ce7688d4302aa36aa34bd0491ffa1a5a21bc50b0a0a10da534c01f11c1297e36c86cf0cb9292e80f8438944311fc2894a1d8a0e16a250ccd0d00563592503c4730f8d280e8b0809b00f237e24e1c94513960d6c4e149e9832605e202cd15500b106ae2d381aa8a2b0b4428a4947859e08da44ac01f1ef10d2e1a5894686d70dac44a434b86ba0d2a4f0c5db15b51cae237872a8437007c10d44618dee11824d5c02d23490aee28782ba9347007c57a414b803e459a05ec0bd02950e16233905a825304a41c246eb865e141c282903704890aae0eb86ea84ab095415544618aa61182408c01f102110162028aa4886f143c21b4999901e0bf24c6c03f1e3d260633382fe92ef0f7c74e4975943212da4b2cb5721a63dfa4afcd191b811f3e71c83e51c5d061613381848f0b1e1451542e78f9e0b9a4aec80b096d256e31f847c92a72c847a7495181c6036c0d64949a1e208a2091c12309e119b6380866c9157272c45589c4912b22544a489e4904f0e04413837a926727d446e48ef870238b245fc9bd22ad22ae1b38944912b0d841af89528fdf32d41ee8caa8f7f1efc1f887ee8f7f32bc1ef8ec8891b1efc1c040e781ce0bfa1b8d137091a0dc2375c1f10dd509361268ad4912737dc1f68c68910705fc0c0803312a121e61b5895f06ca25921abc35712bd0d2e1a5836312b9170642485c0905b24ac26989308e770fd463f40e79126039a1ebcf0323ae0f5c39d482b94be488c289481b92020c2c48f47ffa37a1ffc1f983e71d411ffe64d83e5194512a607d81030951084e01382128fdf0f5c655409981320c023f3ce3f07d631ea3d8c7010cba1b94380865d20321ec23dec0f70eae094c5bf47b18db225ea0ecc1d903111e3e7238c7b07da38fa3b2ce4718f608146e1475f9a1238ec12d8e2c846308c400f8df519f11d7600f8b4504a22e1a39ecd131a1a0f4c687455fa2d203a2288ce431c8e0f9471f436b86ba0da41b58976849b1cf4126855f0a211cf628880df16422c3a288cccd21e21444666470d9bee34341298e588dab007c7c34687909e3b6a288cb21117d061e00f8186890b007c23bcdf31c76094c684428587de395a069c57d1ea102761dc81a31ea1021e33382fc808b021c242401f803e0114090404d9f4e3d72022c01f0446011404e801f050a158410c80d3224a065413f908f0b7a1b84410804d08f21c0c590855b0cc22ab42ff8b2323661e3214ec23b065e199c1804285809a011445540d3809a011414e409d809a011404e404d809a007c2b180d2837f06fc7c0404d803e158c022883f050a23c2022c511017211dc026801f008a09fc2a191ae8a23144423b804d003e263490b92008a2311dc026868688ef11dc288801f0d932c8407446c18a461222343c56d003d144600f804d045d01160229088845f14a47dc404d803e08bc02691310a22285487d8f8f043e09a2117c511009a007c117822719991a16292869d13411a0e10c82688cff1d1c1bf465797ea3f5a2afc55f1fad09662bf85770e1a24443558660820b148c90491f70d561a844d0404d803e2c840828511003e013412c80b91db6158490b821904d21b84369908f0cae198212cc25911dd170605a813e820b041449a44818dc21b4c3304105803e2c84082801f0ac214440748ddb08e624e47869006820b14440828259003e376c240454b8cfe1a0c4d44511a1e6007a251cadd0dcd12061d585290ac90eae2a0922287430e3427882878daa20b212cc287015201342518287015211dc00f8563142a013412c85ec866f0cdc64d83e319410cde1f583f11d3d0b8636c83aa850f3334082cb21003d0156082875c803f007c7c68337003e0b841438221006a34545a68a152482015443c42e1809a007c14383a105c228542a543a1850e0b8450a83a10dfa2ada1d0c287117e0a1c02684810a220e82240c28705c2007c03481bd07421b442f28a7901d6170425b884f090224ba2e0c2e11269152e06f85ef21521bf44fe45118e0a0e021d0c28705c22854499428780aa027414382e1803e01a41d082e0891315bc2d44451a06a197c32081f8814b027c052428792760a1c02a88f0863f161c18f43ab8b16199a1d0ccd7003d0e761b9831a86e31a144d54337a1e2007a187c6fd0bd1051629584410b5104d62d3859f0ccd01be0508134803f01bc0a2801f0e0219b42f480450b6e27dc7eb81d500220f241d5401f803e01540378145142a490443c41b582da06d20a2c14512ea01ba14acf7322110516037830f00aa168c0a2842908420cdc14a8228866f0154037830f028a0e2c18a87050bba16940638c0d084a1084563431f866e09020a2c5a30e0a26642f7850d142a0c543af81450c0219ba187c055003e225214ac06f0bba17940eb81f100aa01342ce8471244a0a54852824100320cdc37584f10cce07e2177c2ef1541007e0378ccd015201bc45f806f199a01bc2d2806f061e015485f804d06fe070423b8eed0142029c85480ed003e02dc010430f809a128c03742f78e0227a2135c1970352039212cc6fd0701093623b8eed1e9d092e36787fe849308fc12080130911076e85e8507236106d685e81670d9105de1358f6480df0154037809c828b08a42978de2818f26f47ed406f818e0c7c0e080e9132a11cc0bb831f0716070402a80c71bb6) (ReplayFast.packedGroup 6 0xb7c3a045cf8b9e24ea533ccb503fe37624cfc28f133d27ee6c88b311db9251e128894693cb028c83d42778b0609da092c6f502490bbe36882ee8d0b1a9c342498b94ce11bc4c544978f92125a4c3c9e5130e27ea5e2c3a507461b4c89e47699a8a1da2438c01f138221c414989fa977b1d647f24a7384fe0cd40ce901092d347dc4a5801686a30da41a5835112d1272e4e584d71289045e08b81150041056e0ad8a729457204419a8996910f15fc44390ac938b204413d899686af0d2c51583571389272600f89c884ef09dc76b4ba98da22ea244bc89706852bce5de8af297372e6c6ba4bbf9c5a38f41678e20977b2ef46b782d31c952ef616a82d71ac52bce7168e3d05b235820a0c3ef07e232d2045c1410115250e1558efa8f0308146a840c388ae250c061415b82b61e02571c01515c61434579488188d211ac4404bbb871a0af2584cb091a192ee613c916c976f2edc1f5921e976f31f41ef8e4c92df12944b7849084f3412413c4b7b9caa39b2223ccd503fe37aa13cc279244a140c22348cd82d62332068c0d116f5056e0ac815b19d1262634d86a5134125be8ce84ac86db199c15c8da120210d561b6898906aa25ba5d9c2010416319a598c2d11d09250668284aa854f24b441c82a704f903fe25684a501fe3fa2326c9950c9a2502523c1e704ea2be209cca3d027228ca502c9250c5d245e8848f6522d91ff64ab8291140907d65198a4706a625ca061c45508a6030c0fa4279a09248943fe91f904f11e165988e428d0f06740ca81788c9b045408b868686c32ec408e880f01fa0c02193cbb3064e0fa41fa8cbc864f2ecc77883eb199d0b9e193834906c2245a080c7850202193417347858c9a1e140804a0d878627d205fc0bf141917162b785c509e11d6636987588eab1b443aa4bb5975212da5d9c3f107c60fbc6604bb18026457a526c8150d7518265268f2b0c12440a5d6c80f06012d366128bad169a0fb46d881551a912eb66598ec107da3b6251fca3f09a628ea5d5c6d1175523de47a8903069e23da3b0c40f0ec12eae36c86e102452ea636c86e10dca048a267c67d099d2e9e0ba902094b313a40bd4a4594b224041828a44974b15d42b98e0697372e6c16b82cb1ae52e6e5cd8d96973b006c8a74b9b85923a225ccc44d09392e5e017802918852e5640a86b8967300140d6849d017e0082068cb39019e03446174b7b9a16390c0668c7a94fb0b1c16f8a2494df02145374773802a29f202aced700a9084e28c82128ee31524893476f8ee61dbc3b849378d1a164231ec9371f11186e31e861a96ef162421c45ed902217b22b1c55d0ac6073a5b8ce4b1c921a347224a85803e2a12479c2df11e52c2668983ed185516462c887b8950b35b46ad825319c126ce0fd8120934b00b454249778aea2a124bad0c50301257e16782d91ae1233608a8165000a008230ac8cd161224022c8cf6f0b210cde19b8615127f08a410746158ac6083a19bc93f066e185411485e311c2007c8e34337866e08a44af88cc866f24fc2f18336927f083c114856311c2083c1148563127e24d46f78feb12e924fe10782290ac6238410782290ac6477c0df8bf50cae0754008801f0e0a24bc1268f61200e24fc42285890daa0f7c4d2493f803e22e47f9893f107e3cf44934975803e2da230ac9350c2a26ca29fc6210c52144a1d5c3ab0a2614fc4ba48c396e225dc64d43098612230a02bc05713052da663c8b6587d638ba4d2c3eb1c99230e46189a496a3007c8434a5b8122342a2a4d2250a911d7e00f875e921b0fd465d4807900e0c1a482c83b0a2515266f783c5179e152417f43a18cce0e8230dc63f079518566f78f5d246e406a307c66705f507b60f680208aa700a40178c4089f3163c49f44978c3613e430a447f8c1e1402184c90511ee0c2447943078caa193c37389bd14c5083e52d88cd14b624048178a5b16a224d44978b6910360c1c5b2890d1eca442c249847f092e083c2b6893b0672154c16a82d31b6d2da60908b6894b740bc52d4b7187d60f4464e4b6d88e648ba5a8d02f16a12da65b483f507d61d347504b6999461d341f48c9a96cb24d4466890113660c1c48691871ee63d946f79225150241225aec0b91dad2d4652d874d039a00fc5634a5b8242198a1dbc2c11f220eda528c1c10e060e9a4d9c935119a24044d98b0886db0d4c1b68a50943b217422949f394b6135c4b9494b8a1e287244fc4e30875222e1f18f2488cb1194231846f113d0d9e44589f313be0d9c4a54b4d969a34e40ac8ce6969b056c0aa8d9c96871a9434d829693d3066c4f441498292133a27ec24d09fa20441344b418dca1b5c32e4b3782de05a40d64a6d8aee01ac80842e18dc20b82456c503207d1196456846514d92cc66b382d91cd12316320865c9187230c18288c48cbf1b9436b865e963b14ac2b7869b0b512c4e6b58e7505a238a2584c30712192c066b08e3d05a2388257acbcb05f92bc64d58df2920b0c2c183890495cb1bec32f4adb8d624232318c6010c612b5630f835909d52ab62a18268955314cc3314925a0f226f22c2c5810b09117e234845f1249286650c802f005a338230bc8110c2d206e40d88cc954f1a7452f4285954e0a147284aa787c60fa4732436f86de0d8c51b482b8c461b9a2ecc5d910552a9637d8b04953324e446e4a798df6)) (q (ReplayFast.packedGroup 6 0x22a452f468191c2007c8d6465190ee3e32326ca3f10f1166e283850313610ec637e85250d36166c2ed8af71209047e1d8811e8b8320448a289968b0f075c0f8882a8a7338dc6b08d091c5e38843da8e3c86670ccc1bf45379f1a083a25cc3e115cd127e0338f8c857f3e34076425d857a0afc00e825c85f70bec3008512878f0a448298738853f1bec29a859f053d0db612682e886ab093422f433f8bbe1b8c45f42ef8a462be490442738432089419b405984e601620d1c2d1067d02f6841852f0446088410a882105de15dc4fb81d500262f941b680bd067620840d1889b003e471219dc81115290bbe10a8f5d032a43248b48c0d0d0e06742bf92190b720884111852f072227dc0ea801506760d542f282ef14e62d321aac24b0a72489c5458340867727dc8b482210446303419d835510c90cee29781d5002a08542bf92190b7245a41108223072217941e382ef86760bbc27843c793ee08547ae81952192303434392190b7208841118a7324660dac2128bd9128a448c4fd436d8a5e15dc10a83c3017b19ec05e9169042a08841118c0d0afe14bc3268f8f06da194418d43c3904211e21a8c4e90301068e13f8a7303460d421aac215044614e42dc90a91eba1a1c1b541dd878612e209fc3eb07a23322070c85f153d0266533820b04023162003c13f0132438c07080e906aa0f1c20d80e1037a47445668007062644c404c803f132a3b6c0bf80b503ba107c0ea82e30a0608c419e849d13b61dfa20dc4e90d7d0f1e04c90e301c203a423980070132046c24f8fe902520f1c0708fbd042a0d548988ddb132a046c8f78bf902021fba1aac09921c6001c04c835502ea106c37d90210cb9106e04c835502ea2b34070800722620dec01f84b503aa015459984390a0a2ec45e84355800e44c404c8bcd023503860039131013200e405480e10232046c24f8129179a47bc1b58355229e1efa1aac4b510c9001e00390e30131038601c80a901c104fe606809880ab376c4ca81bd0b823b6a003c099181a24bc003841b03823e3c07280b7016a265404c813f00aa0d547de82e286ab07041d480e5017614dc3678fcf132a0d0c1188355096a1dfa29bc82922590156003841b03823e3c04c85371bb6015428290bc8a6f106c00381c101ca02ec4ca809911c200fc25a81d50a0612743de441b800e02640748473007e0c6c20d90f903b224d220dc099063608540038ddb132a106c7de81891269001e04c80390152001c0e0853701b212d40ea850317122ca2003c0a9013200e42c38a2f000e046c18d8215096a075418086d10db21b847e2826907020dac4e1878e8b0f02a404c803901c303640708536890f161c121441b90923b6c05a811686e315cc1b74099844602621abc80f06350d4647088dd06263e4414c434b885e472a176d1f70aee225a0d8c6ab0d422a820cdc68107ba1cea04cc64d22d20262060c7fb23ee133204cc64d013227dc1938427095902660258098813f27dc1934099813208541769027013e1afc0d889f70181027e04c864d042a027c4fb819a813f0bb404c864d007608545ea826913ee075428284c1204e40045ea80a904d2093420d87c7013e0d2c1a8896306ae27741b884630f090dc63fe891a85db0264326821516462f8435f819b815203061b5809f813e1e3a04cc64d180a2fb425680c1145e409c5f680990c9a3f5c2828c05007627f40e08fab01da015458c884f0152287c1bf843308120dc42439136818319340708099180a2fac4fe409f849a26ea04cc64d180a2fb4256864d180a0c9c3268fd70a0a08545f68add04d21304810850700762b64025831b013e066c04c409f81820bb4407809f09192fb63268c05064e2f86213864d81d21934210864d17c22fb40744ad38d222b4c73b4be39cde1a3c738464d93ee1934843488991123592326c64d03824494534464d97c22f8c8f7864d16992fe61a086d914be45ba4e1c01f049a3a1a1aac35513852fb621284ac97c72f844ca8be309ca0cc25f1c9f717c607045f5d12517d32d444704be397c20a841c041df8a76077a5f0cb23210e2f6e00f88da969b0dac19c436da14a15fc5f2826906da423a54ec01f169926ee00f881113be27bc134829113751f8e3f18a9d0d6d2f6600f878e97af08547ec4bd58da61b6c35c42e585ca47b25e9c48307951e066b58781187d2f3e2ba836e969b3e144f74711857a0afc00a8710963b11a451e4acf80ba008252bc50314ad29e640a8a78937f336c1008c648a3326fc28c8eff0a3a3bf228cc5170a323c0254fce7319b607fc6f648899ad60fb461f436f8a3a22221b5c36b06dd284e31291ee91572edc8a79086910f2a7c89344d9910e15da1b7c36f1155101e26c84070871272e5099134928b272c5a68944948303dc5678756946f1b643678b1c86a30d441ab467f8cfe0de2504ca0914820a4451b468199120f7c73044c7a26e3ff41228681098d2f361c0837909c619ec8ff4bbb9ba603923f7c7ef07ea0f7c7654837837620da55cc2051ce9111e223820b040231824f1c94b1571002e4fa800a93b3007c4f14879938e007c43c486f93b221ba43cc38314650dbe1b788789543167c09149f99022265c1c884f093b3007c4ec89f8906f06e441b4a6597762a82324c64914c92f26615820519e12cc61ac891114c9047601c811c8e83) (ReplayFast.packedGroup 6 0x204464a8c330452206a25bc52b0df615fc34d8b3121e9124e37f87c488631bec5988aa487fb11a44f343f18a9227d21b0cb2105090d0606a8fc10f490be66c383e51b25027e2df84530a82140c8d3809e83a305f4218868682f73dec114410f805610fc0aa800d021d0126024849280cb14a4453404982f6010c1f882f9081636a40bd842319de2c84627802503a2369c02480651add07460bd8b21189e0be42118cef004a102c6d4852703a215042b482191ab235bc0238065803e032c5ab871d0e32019217cc17b16420be4627417b82f60d04627417b9ade36dc0bd8cef07e6108c6d7417b9b6e0d846dc842102f50d862e585170196009400f89651b52102c0bd41d18b8e0d0462783611b7235bc00f81d119de009406583fd1b6e17ac28b83ed1b46102c4b28da887fb0ff4249c341189e0fac6d143fd8682313c6b781d119de032c012801f06c236e425b854116460ff455d84c91b66104c2498da90f3a10f41dc898289930ff42798dae87fb0d046278d6f03a233bc0658025003e0d846dc85c7083e102c6d98da900f215cc5ab871b0e463d2c3ef83fd09a6165225bc341189e0f7c6d343f183f63eea0e8c341189e074421182f987e236ba0e8c2f90a5200ec13981d085f30d046278db705f21c7c1b0cd6f06c20d04627820b013a36da1b0c4b719de0d04627842f1b460d846d785e307da36da25bc341189e12dc6db89f705f112de12684b30bc635bc6d7801f019e214224dc42f0e3d0d861f383e5189e2c846db434186c235bc5908db7068235bc204c01f11bd0d865908db7049a3dec02983dd1b4d0d062e590f11b710cf610b8f8c85f30fb46d1417b87e636ba0b9c2730bd504b636b86e90bdd04762f785b7152904560c0886902b622ba07ec19d032a05ea07dcf73163e37ba07cc6db17ba2f1a02fcb7115a62f8a02cd0c31fb213b485e8505067a4254260805900be08840b5817102ca2b8404081a5007203ec07e80f90d2a2fe207dc7e500421324897800514361e1202fc33d217a14142608059212a05ac0b8816502e62b84040850709da3f648b489f72186069401c80fb10321f9408e8021035a1cd4466805f025a1244795923281f7198c35f80fd022a03ec17c8f21068248cc0628ac923e621ac522898b177e193219ec33d0ee63fa219ed0bd0a0e13b47ec916913ee430c0b981710d7e028c19e836113ee286c331821504420c5413d85c105ce1e3a1b0c0a30072253c1b0433d82e205cc0d280390cd62fc419e90f912de23344fa4361814605ac0b8816502e642f428284ed22d227dc86181a5007206b449790d7022e233405f8935076a2e344d786d1081210cc2f484788697388c72582cb1c590c660b986be858f2efc16382d512bd0afe18d8321042a0d82113c1611fb506961a5893d21860e441c581a51d022abc5a0822306310696113808d034a03c459382bf16c62dac5a2894708622e1a15fd0c31715089e04681a501e224f4861839107162c9c1a58227132e1b5c36f86bb071a0e445c58b6317022d145b58691064a251c4468a4f0efa2842113c34b164e02340d280f1127a430c1c7838b044e43cc15f830308cb197c7f542bf8dae1b7c35d838d057e2e2c5b18b4516d60b3c3489164857f0ac415f8b9f171e0fb418c822115250d2e04681a501e223da15fc2b10dbe1b5c35d834b057e1a443498c0d18410d2e5e08ba307da0c641108a9a857f0e441c582bf16c20b3c50442bf83e20e341c88267064a2842113c1a5056224f486190f3044d0a661928a00844f2e0460c83ed15623e3406f8221180e197c2e741a5834a089c0d4819708460afa113c93d07220e2c0d282832186105c5c583bb0dbe1ba40d486d70696108c2168adf16f23d445c0868d08c9069624d84b72186069437481a90dae065c37280410cba0a6421182270ab6105c5dd80571ea22acc55583df17cd12de8618aaf093724bc0d286e5093612da49ec6e90dae2cac49e80391f7524f637486d7127a09ca47bcb27033e0e2c0b8848c8e5f00bc39743b18a560ec44c446c1a2f614942ff8c0a8bb71ba436986e10bb61b022afcb210abd0b9e17388f684ef38946b282d11cb5021604282768c134174447433d8286182419e48678dfe0e9a3cccef905410e9e0e083a68e7716b42318a308bc30f5c3cc8326813b0274259c9f704e50eae5d584b2813b0934038874d0bc61e342f1824d013a0e2c1c88867151e0fc45bc409d8a82148c2b5820f0ca619642f185e10bb6196c2b7873b0c0e027420a89d2813b150402b809d0755274e1399082892f3da416b84970f2d229e10c88a69377055445749b18ada408c19b41458d62051223ac52b23ea3f9423a814492bf27dc746895f16420fac64b495f9d2a27dc1f48e8c8e3f108c2f54209841222a21adc2231f75026e03b8f3f0e3e1f6c5a9809b06b62a5a4a2c221000d24160b78b99166d22a600f8bfe912f13f4433487982462f4a432cbb313a5217e37f86fd05d521260298f7a896f12dc49a482b80f23d6486990b89053257c73c8d84901f1bec2ad856117291b0e36886c284e7088c13947fd8c3a1eba3fdc91523e51fbe52b853315d1011657080448f0b0c6c02f83208ceb1adc3c286770cea26a2022c04502f51efe71d8d0915e238ba3dac9d71fbd1e1658686b684ef3d7c13b84f08eff45848698a968e77))) (q (q (ReplayFast.packedGroup 6 0x2d9c066855108c9054e049812d16ce03342a88159171504b666b8093019a0ac407ac3ed151d024e04980cd0aa21b7c37486d70dca0e2c07a89f90bd210a4096409381ea0e440498ac30dd21b5c06685510bd20692078d09f0aa9024e0a9824d01e203342a881f1071e0e2c04982e91fd6172c32f87d902aa1c2c0bc826705222d3c53e8b4882f30e444728391071623a41c78391060a239a0aac1f1071e0e445af847b04ce239a049c153049a032407880cd03e208041588b4b15a200b4049870b097e2eba049cad100ee07c4133801f071a0e441c58ba302aa1db45c78233064a1d3c5078a010e420d7c049415597462b441c68197033e0e441c58b0702f205544b1895912ae25520a9c153072206961c5899682a703342a886e90dae17a407890f102a5056632f8a8282a703342a881f103ae0e441c58229066e09ac14140f1819a0ac466b80f107da2a32078c1f104ce03c40668551056207c40eb8391071619ac44b8221154503c600f838d07220e2c3cf40cd819a1b7c1c686e90dae1b941c8838b01e206a40ac8b5b215a17a40a94159803e0e441c5822d169e09cc1268b2117221a1c0d28a55084e2bec457815916b108b61c881f103ae0e2c44b838d215a2c9c34385c113b106a607880cd056207c41c68197033e0e3c1c88b8316d62d141238b75215a2c9c120823f170e2b2c287801d04b60b145b181a905be2d9c8718179053222ba0d4c25b071a0e3c1c589cd139e0d341a7882a81e3033411b80f117062dac57f86cb16ce0b4c1c68391045903c611b80cd03e20e340cb819f07220e2c00f826701e226dc4dc834d069e22bc8d189c081e303c40668bc1178606a40cb8273164212da11bc1a5019a1db411b839517822e4c365868706fa2e8a1cac1f1019a08dc133801f034a1b7c1c686d707220e2c86189b7072a26e435d84e909c108de3b681f1071a0e3c5c18b6b16c61b2c192874116cd03c611580cd0dbe1b5c2c680f1034a08c4861876d0d720e545c18b6b17162d8c36582c7046d0e5606681f1071a0e441c58267137226dc4e0834f0c990a662f78afe81e303340f8838d07220e543658b8317822c6c133865d011a03c414c8b9e872b03340f8838f07221a44133865d011a03c41ca8b0b17462e4c16f82c913fd0e560f88267071a0e441ca8b07171e0a661668298872b07c41c7839107160e543e98a0b05be2c0a348c58d019a0e341c7838b17062dac5b3869116c60c247f5916b101e0b9a348c22b0b1a2dac3ae81f1071a0e3c19282df1399197600f80cd071a065c0cf8391071605e44dc89b7115e0d34326cbc10d0e09ce0f881d707220e2c44b8273132d0df60f8838f07220e2c0fe82df10e609cc4d3899f10ad033632e80cd03e2075c36f86d70dca0e441c5889704e603d44fc4153938627e207ac38b0722270a066c69115fe19741a381f103ae0e3c34a808d0d0e054c07a8b630d962d9c59082c905be2a3c19b864d019a21ea07ac2b1071a0e2c59787d916fa2e2c07a85211ed21e5c3e4871f0e5e0df48e4471f85ae1b2c5b341538d2a2bfc158870b170e054c38f8b2f0eb62df238fcb6315fe07c41c786cb16ce0b2447946cb8446456234ad0f315951a46276865c8d0f2c84135465d8cba02345c1801f03e2075c1c8838b112e19ac11491ab0cbe2382335c6df071a1ba40d486d70dca0e2c66b870b06f23b6c2f489f88cbb2e0c00f81f1071a0e440788aeb173e2c9c5ad82670f5a26da232c38f0716430c232447b83e211ec5d0464d871e0e441c589ff144a0f1c514464794462ec40ba84a48c33096c0d045d18b96032c4b241a18d1e14740d0436f8ba213fc1b7460b813a478a2f7c15516d5176673a85f71c51174628e86190fea3cd22e7cc4b1926068c66e455f8fc610e2279c121205e1972273c8e10c7e2372116c8f511ca08b4468420384063542270c34d115d132627384e10c150ffe04e8812810b06a4042418f86e6063a0eec64703b9003e126800e874f0864090412583720492183c525060d02960de80a480af150402b432d8a4a201a18bc52b16850a760548473159a2db42e8843a85370ffc50342758c4a47fa130c4b30bdd0966537824283df105472e41ed8b4e268441d829e801f43c40074123902246b2007c57f16ba048c1308ac3001e12dc0c981bd104e0cb42d386a10d5607b485f824301d2004c00c847308421e643a185d9153a22aa0f6c1230afe2d7413084b70326209c2d381bd06f207b40f78275053907b62bf8b5d0246098425b8193104e169c0078ac303da09647f581bd06f20cbc196916921de00fc4fb80ff17b614e2130c1c1096d048e51a8fcf146a169c1d3857f16ba048c561800f03da083c1308a4721de00fc4fb82a1125d098613482290abe10945de41ed800e0c5a091ca351f9e169c007857f096e06440f680e9084a2ef409181ef84fe07bc0f1829b0642083a0f6c1350b4e2b0c00790bf04c20204053909314da0adc0f644b78d9603921d3c57f0247090c00990ee801f003c7c680691a29003e51a86a50d36003c2bf8ac310760d641d8400f8246003c295857f017a43d2091c52b0aee003c1d38123085242fc130902720da423a1d3c52b0aee2b0c57b81ab0afe2d0c007826909b2090c00e82c0824703a42108473001e14ac2bb86a5074e12dc34d8ac30afe132409189348993) (ReplayFast.packedGroup 6 0x24c241428d81261eda145c0930add0a1e04985d48423024c108428381262682139c093137909be049897a84d7024c58c4259812620ea12ac0930c09091e04988348207024c08142418126206211fc093101908de0498800845b024c32d421381261b9a105c093102d081e04986e2840b024c2f84203812613c20d6c093035908060498f890f2614fa0fec367019d07c65fb84d509ae29d20f0d15116ed07167ec81cd0026157a0d5cae11011069e03891268347024c0d541a18342080c61f41a1840e07f461e41138db20a1a087d22500ca2ca2070c4d7034d0266049883b055608a2031c0f305921cba014c8a508de29da006c2dd1f2100260fd8f8d03f600a400f810f00c600b40e280090402003484180e10b963cd45f7879112ee31740778c511c3a40bc0e78ffd187a2194375832303463152006c02900120804087851b038a018c016801f03f6026411980e10b963cd45f7879b0f2e1e5462e87230f921f6c11b859510ca1a4c8218447187a09542068c5e80130714031810f005207ec0f88009210626fa004c09918c600b4046801f03f63cd43c8879b0e7e1ccc39181a110ca410c8a58c4b186e005421f80030012003414582a50226269416684fb1926078416e8e8283433cd43ca87db0f2e1f243cd87230f221cfc016801f03f606840e482af0fa20b3c62582a5051a13ec6498fc3012e141c0048f2b05ba07820f8c029038a318c031810f03f6420c0708f350f223d1c077813318e6387481781cf039a1414375801317be173a0e2c02903f607148178864838b00a410581ff021e018c06582131aae007c0fd81c5013207248418dec83930b64347836e838b00b48418ded1e6a1e443cd80ef0e46460c5ab8dbd1bca3ff4191832f03463732087c02903f6043c10581ff0e9a3782087c02903f6043c100874d18b5043e0fd874d1981018e03181fb021e3f6461c410f80c600a40fd82011fb2309a031c02903f63f6467a402983f608b40148fd91a2500a611681fb0052420c739402980521d940e281fb0e9a3f8c28f825b1e6a1e6c3cb87950e661c8c3e487db021e1e048218237040900a6046822d038a07ec3a68fe3210639cc79a879101de018c6fe88950051018e0fd81cd0026073c2828e1d0f0240bc11686eb048a07c42ec8b1306460722014cf350f361c8c0148063230508de34787d109fe184a116c1c503f61d341f68fe2838b07ec0e2902f191907160fd8c890e9a31f4116801500762f241198c8b1e6a07143ca84ff0be617dc2fa87db18ee321416183230e9231a4540876504b61f42119c1fb2105071664482130f0208b401d8bc903f6314c3a68c7d0a360eb429d81c51e6a1e443cb879501de164c28087c90fb631a42b98c811ffa073c19181a318ee1bac3b282d90c3108b60fd81cc842707ec70e4205991a2ae46e541f19b7e31dc1028e28835318043158c0b2289069610a859b03a5061604985230caa193c2ad856f06b21222067c0cf07be0f4465440cf9d760fac655407ba21204a45674037830a361c01b8d93156a033c62140379ac600dc03d8d8c813f1264024407b830a361c03d842319c901ee04f8c4300f6365428b801f030a361c012840b0ba2362a04fc07b1b2a172c28b801f030a361c04f840b203a362c6aa8f7f040203c629d80f0806f06940c28d87013e0f6401b8d88834b0fcc621418587d6310c0c28d9307a6362401a8053013e01b20c2c3eb0349045610c8566813f358c408801f00f636544fb8d870a3e027c6c680c9019e310c59080df1f1a085c6c98ce503f609a46aa85cb005a06144b28d5d0b12362a067c9f707d6361a04fcd63019e027c1f78d92813f093400f881108ba1b2420b87c707f901ee03d809f084a363204fc09f1b0e07c4116809f885601ee03d81a90126358c03d842f19ca084c6c98ab51886032c296801f08ba03a408a843d082a362c04f80790e121c6c7a5832907f215c433985130c06181c36e80c2822b117408a421380f610841f78d8c835310846c6407b80f6084c0d48d8c8427361c1f382f9079e310c25985a11b1106a603d85a51ac620446c38d91003e178c2388429081e364c67281811b16146c1e991231fbe362425e86c50f2248947a5826f167e3572067c1a91b0d01ee6b1801f042608cc6c6807b083a339406780c388d221b203dc2130466363444d843d1ac6007c6c5843508ae42fc6ae807b0f461d443b582671aaa030c10c82f88467084c6c38d911ac6007c214840f08f233940c08d8b087a01e4457823309aa0fe2119cd8b00f2358c00f87a31e961c8c3c887090ff2310c8d480488427024c6c38d911ac6007c064800f1aba084c214840f19ca06046c5802d23061c6c3918f471e961e6c3b58b3f0ff2099c25e8673009235542ff81ab2245084e6c38d8d042608b659082f8842736340f8c3e7188506a61f382f9034b2c846214197812609620a9c09308e9036632c917a81af024c06b917701b2001c7ec40d9812645dc01d884f016e035c05d80b901b206540ce90f3180a3f5c0a985031122065c7b983cd1651067e163834a832f0adc054867e82f338d47348a831acd056610c822e82ab322c7398e771cd6084c6b6415381ae3f647eb8529025b024c4a2822881eb0ebc03c870e819b102c22d409393ee033404982b101ea04b48d5809302a62bfa096c093025a)) (q (ReplayFast.packedGroup 6 0x2ac60686bf027a27dc85e8529132e11e40da8e5c827b303435f816d02ce0dd40b88045016e02144fb90bd0396092421d84390a0627942248247162e09045fa40c380a608a2055c0850dfa12cc82a8ab6808b13a405b808501561b4c56e85bd0eb204f4061910d1e1e303402240c3815602dc40885c30b7202d47e884811fd6030c44d8e348187170c2dc8478815713a404280c3015605944b88f8882cb030c2d280aa827b19ec51340c389d202dc042910f03c640843aa8375066902ae05b84e9010a02d47e880c306ea04f47f58173015626d40b28479113629a471a4165a09220840d5852715f902ae0ba898520921a5c7fe89f71042442421c81e702ca2fcc055880a82eb11e444d8ead1d5633cc71a4173827a030c2d381b1126904f606180b709d2021409a853500d504d637d8674826314bc00b40c389d2021435f80c30a1a079c539827f1e560742061c4e90eaa1afc05b8085016a3f440618a790ac22b92061cfeb018610a459a40c38262007c4e480c31cf6227475741319c6a22046068af2818711ac06140eb826218f418740b781d602dc37e8085044604d482a85e8826b02d4238903a81d702dc4fb80850b4a05ca05bc9f7010a085411182211fa204d4274841b15ba0dd405b843308763ff413d8a55238502de09e8fd1026a13a4042821508360dd405b8bcb204203ac18d83011a0a3d9449a413d826a106c1ba84e915ba021411189f7042a088407580b51fa200ec2ac8fd719be09ec2818a55027a028c1ab4135816a3f444fb9169010a08541118221016e0d441ba8a2b238602d40758fd113ee13a405b8085042a45a41a88375145643bc009862d213a1a84355822304420c6c09a817e81d702dc04286fb062603ac4fb822122d2485c297821521de45d400a81750b4a13a429a83510c5a0dd4350909d238605fe1be912682eb1bec05a8fd11022299471885a5145503ae04280eb0ac2156c32984e9071504f61e6912681d72b642749020816f021460680eb027a02dc56c413d981a106c1ba84e901d605c47e884b5063600fc85e8f55057e141c25291b103122eb42038ff481d72e9c36140b7901e15842ad865302ea0e2a042ce1d02423f4405b837501d6021437d86ab003e3f640e681cf002614141228a85030e2a0c1908476810b13a40e68015016e0dd40e785070586004c28282450a06004484189f71fb202145e59021060208dc82481c4810b420c15880eb016e420c09e86a30cf219dc12b80851fb23e344fb81cd002610e481487bc810b1b6418f808504fd04f684184e90d6d03ae7e880eb016a0bac42f8117a106048410d40eb9fa2234447086fb01d607340e781210022140c08b8991001223140fb4117822e22f2096c3ed18ed045e0e78503039a004409086fb0616002458081f705e613ca075c0b706ea34147e880eb022e277a075c0b7068e0dd468290690f0e1de4075811793ee1d2a075c37513aa0d1c1568d05027a3a444f640b7a106106a05ac0a913ee13a40de80b51e4e05fc3288eda816b02d440883751fa202dc21c8ffd20d6270a05bc811003e139c03540b5822e09340758edb017602e405b80b51e4e0dd409686ab0d42167c162912704b22784177431995322382096cddb007e38742768d15217a263409690210a0608da075cf8d00ce06f4441811701d62c8423981b52359045e27483310ca22652075c1bd0152308c52c84e9037a02a407580b5063a03a40348c23047e27dc05d811716663a444e8417182e20c621a7c663125d0a5640890a9013a17b20b5c1690e02188c3fe4169885210bc04e870123c6204408e416582d20f3208cc2951771016e29288a2807300e400d811900b6006c01c816502d60d3a151c3b10d36081a14dc8530a4a482414d8512853314ac352859f0532144a14ec0111a290a6e2bd8206827f0a6c1f4813e85370a6c1ef83dd19810a6e4868ee8843b28541304005800a401a0ddc21d0376231a131c58f0e7506ee126892d04fa06ec1d9824d04fa0874151839b0f161e243f088eb072611a42e1838320ee13442c6829b140e0a7449583f704c622ca1d9c30b11f50e4e23089228547007c4f782a31325087613e88eb079e2f6c10e40a5814a3b6a10ec3b307a20e4c10e8c7916462d9210ec3d3043a09a4370853322ee1fdc18d8ddb0601087610e819b210e48942988473007a03a21e9c6591646421a1d9c3d3017229fc033863507662c848d643d387a20ecc59080b90f9e151c71a84730f950f468d5917723a20c0c78783d0879f0f3c47543d192120c1447d43cf875624bc33184810d050ac62748adc8423130c1584033842200cc01c80e4865720447a9899683db04f4195813712fd04ee43f8a3d146604ec51c4093812607b21d8c09307610f360498904875f024c3f743ab812625121cac09310f10e4604983aa8363024c0d840078126001a177c09305dd0e3e0498bd280ab024c02a433f81260cfa1c6c09314090e2e04984a286fb024c2e2436f812622fa1a7c09316710c1e0498306865b024c196434b812612a2194c0930911029604980a4864b024c51b42f98126185a16ec0930b090b3e049892480d7024c03542cd81262542098c09302610b1e0498684818f024c06341b5812606d2082c09302090b1604987428563024c57c42af81262cb2152c0930939001604980048533) (ReplayFast.packedGroup 6 0x34c423c40c79bde07ac07d4039807a0c0c0df80f9018e00e418188e106f60b9c00f8e4b150600dc48081db033d00e60758039060604240a1913b167a04d4126830302f504d607c830301d604240a188e1003e00e489d90a7026a27dc3f5830308e21dc20a1c13501d600e408485e50bba0c0c4a481eb0b3a168c1d0413581d600e418181090bd6092c4a481eb04e2429c0a185a30fe20ae41a29175214903ae07c830301d5031e09a80f900720c0c0df803d1fd611047ed917722b6031c861853303aa17ec2fe82fd109a004c4f48243183904d68618303037e03e401e8feb026a1b848bb915b15e904d607c803d21cd03e618181090e0203e409a850f0a0e2c14146827310221c044fb811c826b03e418181350a160ffa09ac7f101f104ae18288d281f3042438085e9207a0c0c17b803901f214cc8d381d5026a08a207cc66d02120c0c17b87010bd216cc89d85eb003600e40df803d02560bec0d487cd217a07544f48013237603e2095c303021214cc17b4039860606fc084803d02ce1c04841913b0cda0bdc81e85e9061216cc095861f0071059e18181bf1035042608484b31f1a0c0c1d38336824f152c7f340ab8b4e167c1084087801e41aa022c01f100900ce12680330a523e7a019c24d164200cc2408007239900ce0198b21049a1b6c369808701b2149409380450156059605480548157093406c86e122f62c8409385250db61b4c0438033008a44d42dd85790b0234c41b580ab087212548d98381019d02ae56088110fcd01162bc8581008a10e432b881119d62eda022c14f0b76160c2bc850f0dc21acc26e80ab14863a3c46e403396420934369917b0a4a14f4370861f0a2617fc0b28033008a10342138843132a133c56a4033823606f40194165849a02ec05c8204808b14f4590824d22f6149409380d922ee144c2ff83590c3e1b4c69889951bb60cc45da8045070207f2093c811049a049c06c8b2122e611cc29e8423132a149c205841f099a430419886e100863d0489a8499116a46cc72f83df190d04d600890fe824f1b84369824d22e62c848ed80070cc1006e8bb81130846006c380816904360bdc0938221224d049e3808169043609340d34113896608ba01cc6012421006e093801b084611c4912803902d61c040899211084611c491280390e02044c0b486270f5d049e23892250846093456b8336803711c421384230e02006a01cc65913360cda00dc7b10aae15742ef9007130608b432983b90cfa006c14380390959048e36c863f071d044e13985ff0b6e46ca084c4b30e99030e259824d018605ea07cc37b02263072075c1bf1fd502de0e181ac810b00c47b68cdf01ba021205ac521077902ae7eb8230801702ac31186a70d3a27ac430860110ba1acc3588275164620440e781d5234e0c4c0088549001622aa055c9eb0a6627dc35380b50d3a0a5c300862f014602ac35986b1232e0cbc15b82e1217a101205ac0ab0d4e1a7430089f70a66302c141885d04de048a055c64b014627d47b28d050d66180408480ab091e1b148ea862f0a622044360908681571804353869d13ea192c051862910ba0a7416240878a4a09642b4404588960f1201ec03d205e011201ec045007a1abc35890c30d1500f60229177007a021c27480ab016a11e4022862513ee25d442282c7088a1a02055c9f7113d028e353869d040500f601e84b3061d021e01e8045010e1bf48a2836f061d021e274803d008a02d48bb853313ee25d4353869d0406060c21c843b080211e201ec087016a02ac01e85df08f100f601e84e913ee10ea01ec4e9010e14f402285250db61b4c370803d0c4a0804141403d89d202ac043853d008a149436d86d30dc202d405180b7007a10cc16e8bc7246a144a01ec525007902de19f8478815701140438525121642da043c045015616fc2dd853f010e02dc5d884e901d63a44860917081d701142ff885d0b8603ac71890a10a62279483e917081d713246a38d04816f011405580b70c0214cc42e40b7808a021c07580ab0b7e242c2e186e11fa214cc8d381d5002202dc11b916e81d727a43598bca816f021c05585c30b7e1b8402280b704521acc4f48236815701148bb80ab09d202de02285332186204436d86d30dc23f440a88d47179646ac68a89f7013208a40088013002a46ec8c582fd046e16f42188feb0f7d02ae37080451fa2021c2748d470156189418d90c3042a34545e580150b3102ae0228d1509d2021c6a38045002a462c00986d30dc23f4486189f7042a2f2c21c830105ba03e418d8359232215149114087a2ee0112042c23f1109011627480ab008a02dc04280b51fa21a240a88087024e1afc8108add026a27dc1ba80eb0e22265c7f58e2f1c7a35841fd8e20824f27dc02280ab02ca021c05b80851fa2049c0b386ab0d4245a48788711013214e414f8fea82cf02ac3454127808a02d47e885a5132d021e0558045024e27dc0438165a0fe0dd485f8180810f02ac093852f008a02dc8b490ef03022f2c00880150d56021c3a581650586143c4c083a708a224ba0b2c7cd125d021e6828f7305fa021c322857d02cd04f61f58c78824f02ac05b80850d7e408409a89f706ea04f47eb8507007605947b982fd133224bc09380830956059e767849082cb34143a5892e827b2f2c497894105f902ae02280b51fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x6c53441d182262c3a042c113093500c6089849b02262c3c8bb86db010a16e47e48031220600f486588110226093402c801b05ce00dc7258a831c5a335c3c74031822609346eb881100620632042d16903a205bc40885b70b6a044c126803b19be0a94042912683a32044089824d0bd6375c21180850319072e08985eb061e45dc2138adc81f314a490b80f8838b06c405240cd86a603320c1c6a5030503c60d880f083871c1414a4049809220a208ac529022906fe2718798837329c45e641b584a61dfa04dc251013506c604089c2835b001c3a341ab800e34c20d4c46d0f121f843c38fb50f161ca437b85af071244fc8808386834f0dec01e8378806300c41268abc834311e444d8000831b221c8e1418b950e2eda0bcc01f10dd057637d85350405056e38a8fe7027b156c183405780ae11e206ec0bb18f1006600c801101ba127c66f823e82531214210801f1c5e43c409e4123800e4802070c0bb003e34ac0704111807a0442070c081014b007c3d088de810302ec4088269042a204413480bb02ba409400f88e102f202ec040881104d2079c0f280a5017327dc09f40a58df6442409185871c2d020600f88e10176204413481e720d6007c4718bdb014a020411c823d11aa187c05c8b2114fe198a05cc0b91db62044835822b003e22bc0c58782814b007c4718bdb11ba007c05d913111ae056c408826903ca02e40948633014a22bc0c58e0b01c1062e4088269003e11740748bf308ba09341fe922f014e01ea0bcc811067a09a20adc01f102202ec0ae88d28223007c4c340f3800e48e202acfd922ee0eaa003c1c119ae03cc18a83ab22ee03a46ed899508e6001c1d48fcf0da222b47ed82a50bfe12ec49a400799ae03cc1d5917701d211cc29981d5004600447c790c3000e0c544fb9217049a03241cf82cf071a3f6c27180550d120dcc34e81e1058a1ef43ab83d501ee2dfc45790d502ae147c36340f393ee485c66b81c10176073c7ec850301d2265423980ef854a449a066c1371ccd001e0038315049a054c0a28fce817f06040ad88af003e000202bc0bf019900060008e69236a0442000c60d0222010c0bc8c8300020d6c079400181de359c306811102f21d340218e3505ae000447d89010cc612042ad8219096623f46f7863f1f220ee44ae840300ad05e60778b2110b2198c0bc411186c2471a077c4b5238e2c8473289f701dd03ce1fa8e6481df154414240278a52150408b40018002371c10c8e6507ea320a000ce27059203cc0fd82df0002320c01380ef0e5a0442000c2251cca389c16f82c903f60c343ba87770e7e1cc400081de81b3062c0c684210d621a9456d83a9032a1d8440880d92359062e2d3859f031618742ff83911269062e2d3859f10ba144c0d183170546153c18d818a831b1a9434d85a70b3e43940d08997031a144c50e825903dd063687281a10c3a17fc0c692311269063630e89970319068635886a50752065422c84551022242c0c6c415076239720c5c949210506263b08458830709cc0d1417f8a46045a0bdc46912c5024e04984e30d5e0d3a049c5a50d521a7c0494175849a1aa434f86af02ea024c33141758b4e093401e86b510ce1aa434f828302f61b84043817482f7109421582f9050905d6458824d09a2163449d88e111e2007c2d78611209e118c493410986d623ba024c2d505a6012202bc057021105ce0b9892d052209f20b9c1bb054d05c600f8811245a1da20b6c50b0a0a045a0b5c28f1b9d05a6556811682cf20cc46040ed81ae03b209ac3250d4a09cc14c402b8056009c61741178ad612cc2b2405788a63d4402b8129017d04262939173210a1592077c73f01de0acc7ff40fb8176421a078c01f10e9027e0dc834080cb019409a8d7b013e107c6bb409f80ca027c6c18135084a35ea04fc16b0b1a0422032cd6102ce338c6bf81351af6007c03280fb1b06102c6bc80790ae603c455a8b2318821c2438d87231e961f7c2f387f3013e35f2078c1351af6102c6bc8d83003e36040788517188200942e840fb82d2019609a8d7b1aee045c8788c4107da36042f1806502ce338c00f811721e231046bb81351af6103c6bc80790e121c7438c80cb005a354c07d87d4822f35dc0848c4107d635da084c117026a35ec2a883ed021231020b4c135084235ea0b3c1671aee05a46c08b2102d70fac620416982ce0fa46bb4167826a108c6bd4135826a27dc6bb4135826a0f9c620413587ca045e5908d80821303c46bb83e91b0103c66c08d830a2e102c6bc85731f1a07ec10b8d611aa6172c078814a8177007c0848117017622f208bc1170b8e136c7c68109031a353408bc40902121c1408b41219fb20c72084c74d02123e3409a80e9024213f42398143a44a04fa09ac1091f1a083c5eb84fc821329a41758701022d03e63a689b081d707ec09081fb01f102ee0fd80bb0012095c40880bb0e06190435683110cde19c443080a31fde0cca05dc10901d61c0c09a80bb00ca208209ac4710c163d8205dc1fb01761fa2084c0eb0b6e07ec8e640fb834231040ff8d52817703ac0fd8f8d0176070462640eb84661c0c0fd80eb0cda26cc00485e9207a07cc2d986ad0cde14cc1ac861f0c6103ae11981fb1f1a007c38180fb1a6203ac0c5889b19a232841048121199d03ee0fd8311242e03e612b800881d7) (ReplayFast.packedGroup 6 0x14a46ef80011022385413d82671fae000400f8d370d921282030c079044a32f487980611a6d01e62c680011de217ac0cc40618002032c00f808d00c203a441740759cea0b5c6b5406988d20002033c46906d9008605782930c85007658082d70596357a001d1ab1f1a2c8401088e1003a05447c68069235624bc00f800301be2c844fb90ef01fe22541f48078803b020445c8081125e020449a8081000646ac7c6806700d2037c06d80e316420324470801f10ee082c1668075003a022c097890109ca285c205840f1106191c28c818709623e44110807f0f7e0b2c7124081a3563e34590802080ff1cf401687b480430eac331400393ee003c7c6806700d2037c06d80e30112000c01080799f1a088459091ab081a037c331834f1cb20934422807e80433e3400f808111c244c4078400380f2053c59080e301b6037c7c6806900ce46ac044840d001e1464040801f005a093406483bd0f361c8c04b800300ea0544010848702060d2c0a484eb035a2a7203cc14f005a2c8407180db01be3e3403480672356022420684d1001e146422e80c9077a1e443cd8f4b0e460fa47398e6300f22d5404a82210cc6044c2d688c8829f037c590814f003e34341f48d12829f2c847c682212356198c470408988e6003c21c814f0112465426284c6829f11cc21c8089232a008408184ca823b1bec08e4115829e0ffc4f140e181760c54070404983d614a408a921703aa42f41d283a30e2e004c00a86d10d9e06440c982ff00920b8c5b7824280930d0c15e8049120107ae90b872483bb00f43a3877310c506ee4428656829b19e40a641739216084a0a2c2dd0871027e2d780af08de027a041c083240504ce4d58c6a81bb27dc0a28ca501ba430c10c8c5718f212cc4088c9b22ee154c61687b90f223d1c46181330a82016c1968c6a82a7007c2e688de828b078406e4141922a081a07ccb2101f1028e48580a2823b1204330871502ba408207ec0eb119502f60dd8b21049a154422e8173125a248c39c85af01661fb43d48443078224a45db89390846376a052c141028901360a9804d014a420c25985e5023a02f4796842101e2088484340bd817a005c0d340bd8852109459a811c809b01342128429014a16e408e9083042a303407e827e809b0294841804d042a3cca026c0a52106489c25985b92152168c2ce8215017a0cd4197804d0635076e20a90490afe0efa0a9c1dd014a27dc0fd404d8cce078c026411d814a169400b90830442047421080a506d60e0484184b30671047684180a5096627dc08e838106d6054c1898a690a21054e0a987010635054e25982610b6e0cea08ec0a5210627dc25983150e0a087408e41358d8a42041bc40a583b604d40a99083014a485c4fb82212385079e5348000826b420c1109217210604d40a980a50842421a0a9d0830756420c110908303ce054c352832503c214ac239842103aa0044162813e83cf0154855908283bb088484141dba10604d618a813483871bec40786f28317119c7ca4145995e0fd476940fb9f1a02ec0c580fa802f005c2458135002e070c210809d0289070e09a809d038605de4fb8284826b27dc00b800702ee03840d085a7026a109420c828502c2069450e4135802e485c00b800701c20a1400b800702ee03840d081db01b2112c09a41db802e001c0bb80e103421bfc2d381db075229340c981dd1269076e00380e1020a076a070c0e102f105de00b89f703ce051666b8be8828727dc8434029803e37ec688824f1c89005e29b90f113ee005c38286ff005214bc8fb817f028a050c21283268287050c0254145805227dc00b86ff0e0a47dc0bf893f0a5e16a42be85770da603cc1d181ef032206541768761177205dc8844143828a42f425640298a5e4804381912503d6064c0ca850b0afa15e42ce828b0c7e00a42108f5103420f1400f831880531c0c00bcfa9032a34c4297801703d607cc2bc859d05161d84786861a802f3ea40ca8d310a5e00a4285850f0af216740b6828b03ee005c3b0893f00ba0f2c257891680530e942978029084a050c2d486b1217a2b1a0a1c09d08e2050c19b40299a620e94297802903f7027419340298b521ad435890bd095a00a20fbc50b0afa15e40b68f510bc107ce7d481950a5e07ac285857d0af20a2c7a8863f078a1e320f5c07303c207aa0f7c17f178a1782039c70300e507ae38184ee83cf027453085db0af608b40b640298052079600f89f0805300a400041e18a4a12cc0f082270c9e195419441e1896606141d8418d802206320efc1b309aa2afa0edccd7210d07462108000839711ac234883c836b1c0c70b41a58a8205fa0ccc5cb081105f62d78a8882df1d540ba86c28227093449d4101908e135445040ef834a00445714085a2d210d2024c049173501fe49d84f911c101ce4888664804b00940da405f84b626ea018c11300760934018808503a2076c02f8073015a01fc21481cb23e649041c0834302023db43c7405f8062044c8b4924123e645dc01e81db049a0744208808500b2171c21381df19ae2f5c077817d00be09fc0cc910305ce392471f8b97174a1642077c1df19ae09340ed808503a2044c01d847103aa140c66f816f01dd077e8b4803b049a0744208842703b6021402c85c7007238bc7198e3b00ca38dc0178573126e345471e41db83a2)) (q (ReplayFast.packedGroup 6 0x1263a685290ad215040674043808613b40524045829631ea021c0a5008601140268c99006e32e416b8c7b000e00cc024803313910116021803303c231ec117831d002e0baa021ccaf00860f8c6544043808632dc01b8caf18f6007c2e6842d185e00ac0688413195a259428e81071971010e65b8caf008a32a40218c7b003e173403f822f0966237a03fc529184a060407480d1109612cc0e94045996e32bc65983bb172e1ee43ca87db087631ec0229177197101f60cc8c7a80eb225436a83ed018100ee188831501f900be0198188803327dc00c802f19ae43cc843402f9fae14140378031007600bc4c781c4805f2044018801917ae3f64037827b138a0c540bc40199fae141c282850313ee43cc8b4806f00b200c48bb807500ca006400f88df1a66109c2088081010601fc0568ea31d5200bc05a87911e8e3d2c05b8e030ed601f41328267007a40844188dd11bae03bc0fc40b7806200ec037898f02224252056c01f03323a841b88ea681073ae40cc8eb680ff1a2403790f322d201d400c8031003e237c699842713ee00ec208808100b201947eb85050d1a3a8c754802f016a1e447a38f4b00fa380c4c780c913920b4473f407d803e1dac59f826500fd006603a89f721e630cc03a89f71c5e43cc71c801907ca01f203ac06f00ea00647ec8217037501f653d800080eb01bc8bb803b006243cc4fb8fd91fae140c03a90870cae01f40e2801f1dd501f64088381015a375c5f981f90d5a05e203acfd70a0e140c7ec89f721e645a4037803b19be01640189177007a02b4041909500ea035c01e807d1bae195c2138add20422fcc0fc80ef091a0bd405b40ef8dfe077485940d780de00f401d80ad00fa425404189f722d200c43a2800100960caa03ac03d029a1dcc22e8745091e05c40aa892d0f66172403a406f849a000c078808b01ae01bc07480550e8e03bc4fb87ff08d20ba2037c0d7000601bc37f8f75024101be00180f101d2015401d80d71fae3f6432b81a70a0a078c0f4867b098201ba076cea302a638ba06bc0f1000603a406b80ed01e221f2076c0f100060704076800481ef000c0788a6a801f0934007852f20020bb2079d02f02de2b92002c00501e32c844fb800700060a12034c003000e0934034893a8117000c04540ef800614a44a940df93ee037c19c8849170903964fb888b1da5038e172892c81bf001c72340db88e200e2064c6eb03a9030e00f8e2b1a0e094c6f840c1803e1c3205ec0bd0066093403884b322763db401a833d01860ed205ec033049a01c425991ab05ed02ce87b83ae813b0854077408b800e000203cc821034100e62f5803380721174019809d004500e68788033009a022c25980b30a5e00c421080f700f21dbc00f8425007222bc05e8157217a0f5205ec7531e0a0fb434c40b38066022c2598097964a0182045c0bb03a201e2044c69b055501e60198767000100ce8418033009a14bc4a680c2806701e404e804d0a5e08a419392251646076c2ce803280f3420c31c804d013a2522019c54d122e2884884402985820edc5ce402393ee0f5a00ac46911bd001e0d88007240229a2002c0e9000702240148003041e001404b84730116005401189f7000602cc37d89cb006602f403c40b3920224d41f88f28812f02244fb800316d100ce37d895b0f5600cc09e408b84fa00540028023007a247c0dc8a128113093400a81c4800b00540d88089011600142398097037a005412680a9123a005401189f7000611742c789190b5a47444d188e90fda02cc3d4844307820aa204bc01512410016045824d08e6001448187bb11fe23e41b2873a800b11cc0458005002a0934182835d012e0ba44878263120d025e2398005060615244fb8003176d022e002830301162344182809711a5022e00a88d6811300541b58003070227dc3f34005800a00a64fb8003242e421a002c02908e600544fb8003021226548db8c33037a0012014c0150152042200ac12308e629a40038123002a27dc0018c33224e48942a4808a802b048c126856d0a5207044fb8003049a03cc0d5803302c205b408b81ad02d21b3c2a085431fae2a446ed8995032e075400a82c1068a0dfc0b281e5176d008e011908303c200a44fb8089084a03fa044c0890051008e00189f716a2013406087472472000c0149169038205941bf83230a5e09342d4857123ee26546ed826b01ca44b48778023001e27dc0648a408183000c4fb824d038a421a043c9f716a100a6026892f0006036c06f808702b600a43318229009a045487786fb05e2250a014c04d125e036c00180df02b6021c2979201001e27dc126855b055e15f42398429084a05746ed89950182236c0788029104e44b45db4029a27207c401440df809a00cc1bb40db93ee093407d40cba0a6174a04bc4730a9224ca04acca5193604cc616408d8a4e466a045c2290c290226001816481033ac471b85cb1d6501e609f8fe704dd01864fb8001102202ec030808100f23bcc10b81e723c6022400080810176018410b8cbd00f23bcc297808b0002007c417408b81963f5c69b408981d210743e3810e810301840008219017501fe269887080c3000405d8061000202ec03c8ef3009a2522030c001003e12cc11182250a5201fc87980611a6e10dc77985a9007a024c4578eef02ae30346cd407f997a) (ReplayFast.packedGroup 6 0x148c2905d00da1cac01088ed0972294a002c6250c3a188c605892d211e23ac42e8033009600f41a38005000e207440f897312f206dc03086f706ba119c09284f4800b0d1c312804b0c3a188c8478c0b125a23ac42e8033007a0d7c1b4882303ea20940028a5308ce0102019c625009600f44b08a3300660d8c4e34041824a2922019c625009628cc01e89610366013c011861d0c461bec3448001006624b40338b1d1f0641cc26884d50f161e1c3c486bd14761ea47da87e10082080c05185ab211e28e403787130f4a23ac1c280910a2e137c7ea40418c7e097c48840338c3a188c60581410065008e312804b008228cc01e89610cf628b41a686791476013c26a8f83004624b2020c625009601043bc87870cf6246c02a89130df2482c46d40418c4a012c33c867b0d3a19a4312803d0236246c0308041006e015448981ed0592018c74b846f125a24541254063807a189433d869d12360184020869b0db6485c14080e28083117401e8625116219e433d86690df201840318913060601040f68397055a1e2c3e1806903be24aa034c623102a189401e897d12ce28340ec4063922607b40208909055a3dcc494406186920d7c4b54041819a3c2c4bf40338066010202ec293013d016e90b80dc804700cc3fd4017806617a200ac2910351000e12d81c8800300cc05080150066000c530857f0046020c82480170aa200040348033125a23ac02d85af1ed620b48df40018046000400a89f70066252c8fb80030536109460684ac80b700cc2c6892d11d60d9c45885af019627cc8df4023802a00cc0018a610afe005c8fb85230ad2016c03d904904f2087c0304003806600544a591f7009a000c0118051017600bc912910900ba06d402d80c50261017691280330a5615dc00b904900b5014601a81428047000c0118033002a47dc896844d018a01440bb402380060054019804d210600bc91280170e0e008c026802f006633ac29789690151008e29780330b523f94069400380460174019802300fe000c00b805a80bb10848d640518066020200ac051164200cc0448051020a25b40d28015010602940ce817f0a8601e42cf8ed720020134846803d00ba11744fb817b028d017600a808900a206940008421176d0056028808902fe150c0268033020a42340d28093007a007c606807100f6005403f8063017d0146026859f0b4e022482c8033005e01ac00f8811002a014404b807100ba021204bc03300fe489404b4051806601ac0269059005e167c2d3808900a201c403f802280a30144408808596220e5437f815e80e32044019804d00060294249805a80d700d40cd80330106013482c802f00e2024c2cf85a7011244245d4808500d602ac0cf89008157167c2d3804d20b200bc8848ba9007a024c038803301060214035854d1e9205dc2148421217a13dc579863712c10216225844f13ee0212038c5a70066013435881a30306180440880830b8601c426c81188113416402686fb015a00bc2d3859f0156022455240ada0b20134019818501260472054c04d005e45b4026802f018e4422030c45f00fe01841dd878c805f00d411440038b860314001802e80f3000c03c40a780060382052c0030311028600181ca8117000c080408380060682040c00302f101f6001816680f7000c4e2407180060362037c003027501b6001860880b3000c02c4069800620da033c0030271018e001909480b7000c4cb4057800620fa02ac0031071014e001883c809f000c43f404980062152022c003105d010e0018840801f000c44c40078006211a002c88f0007000c02a8004800701bc07b80070006013c034864108fa01242b0855b042605cc3ac81750385001e0079239000d000e91c800f0006001e033808a800703c4022801b0116000c00383f301c9001e03480f10036022c1f383db0c82001c001804301d2390471f80a7014201ec42d404f86aa022a022d23906d5003e4fb804500de48e4003808b01e2000c12680e9204e02a4716800f02f50116045824d01da022c00380f100890126024822f000901260458049049a11a4465404981ee0124078804f00de037c106801a809f0d1c0348a5101e60daa024c0f100061d343ff404587ce31e2021c0f10006039a020c7010f5d00d68d5804101e22d1c01a806d00a601c411291ad0cc6010c0788b47017a00d40368053009e0a2402b86e12319010e078803500da014c03882250045010601a80f100da014c0388225004603c45a380bd067a0f0c0788b47017a01c411280f12356198c0bc402b8066451200dc043008a32a400d8421196d006e63d804901be172c00f8517008a32a400d8c2f0086107c2058cb3195a15cc7bf87d70fba3d2c39085e71962010401b8c2500562cea022c04907760ce200dc04300b6006c63685750092037c021800300b200dc2118ca90de21e543ed80448037020464c80430006016401b801b0092037c2119095084e10a46548151007a32cc65b851b00c632448ad807d1971020602480df009a32dc63d801f0b9600c446f407d8d1a125a00dc043003610a465b804900fa037a02dc429196d012627680810092088c64c803700b62a0c65c405b80920204259805b13ee033a040c04903d631ec10c84b30086000c23c8821132d01fe00184788093010c7dd874d002201242389007019d))) (q (q (ReplayFast.packedGroup 5 0x3d143e08f3b09ae1bbc2d680b1158a1e9c1f0818a801300240074031801200ea016c009125900ae00488de805300240e2402780121eea010c00900a5007600488b680371d3400640178012005a00cc9f70041005e05381c4802b27dc006c02b001a2c8400a801700390056004800d1642005c5798041068e14a400091c7176e150401382790ad21c5424080190576095449688eb04fa0154376801502d500664d480290b1611142a44017801214a411180170ad10036004802b006a22248e182d705b230cc3c7804d0022146400c8a19161200b4020809d006231f46fb8e571b8a030402381c7001a1c6c3eb86cd16f6020c21e840d0022280c00d810d01e9003629d873f023e2bbc0068e5280632c2416b8c33009a0eb47b487910f361c8c0188c89112a37246fe804722c204342fc40319ed21e441d6801107da224c62986d5038e2f3c2ba853b08fd00b6015888905a22c4c0968276805727dc015803505b500ae5908c8d13ee0fac72d40178a822eda008c03519160fd473983eb011a3962004c017001203e4004874d006a004405d9126802300ac008803908e2002404783c8805700240e640178e02158c00b856314ba00d4004874d0ac602ec0c681d28037393c1f68c80801312cc06d8009096600bc0049225017a12cc05c400993ee08842599087102200ac5344003800627dc64d40038006000465240038006016400183bb185a3cd43c88f4b09da00fc01940038776000c0048c2d1e6a1e4463c8f4b0176086401f4009877600c2001c3370006329c02d80088007019464d8003003600c40168515191e0106197825d04921bac0e78f11034d000e0328c9b000630b4018c03121e600ca018c1590062328c0cc8c7880670cdc004cca318f2002411488a8805b00b4653805b194631ac2ba8c2d04a6326c01989a4805b01046358c9b185a165c03b857504a600b428f858d1e6a26943a48095056a1e443ca81371e8e026c11a8293015e11b439b4041985a31ac03b857504a6326c7b489a5056a1e447a3877b046900fe3b787ff02c648945b98c9e8067172c63c4025800a198a011c5130572183a010c03d037e00fc150400f810601e43938696800f00140008b150e2a485c52f40058046001437d82030c4a18fc49440058c46187442e800100461bec00284d10d7a0d1c312804b211e302c54e892d11d616ac01e86891162461437a8021001e0e640be83c7000e1e2c3c38517015e451c3948fb501aa0094136400f868e1344839878b0f5200cc045800f0b620fdc09a4033a0e61e2c3948aed07ea0e1a010c62504f90016312804b0c3a188c8478c0b153a24b4475885d0b56) (ReplayFast.packedGroup 4 0x2400f8035010e14a44fb90bd187e0fac6b2400980020064009810b000e007c008800b012200744fb8007135a002200cc9f70026006400f91ab210d0066817810b000e007c0f08011001602444fb8019003a129c004401d9176163c00e401983c217fc76a89a914c6193c32a84950289004e4fb801f006a45e2005c0430b1e0082004c9310b1e00b2003c0130032000400580070cf609d448040078012002c01e8379000e2402004c00b12020064000818f0016007c003800523fe1c54553803106220c54075855100fa0124004805d13390066271801391f6002e4fb800b0032007c085800c8017006400291ab13ee40bc8bb853303aa004c01986b30d4e002c34e86b1087210ec01c9217007600dc011858880771ac403a4039813200dc09482c9018500de80f82730bfe131c4014033800200f400c91ab13ee45dc00f80110066485c00f8b0900be1e3a019d177000a006401e801f0ebe0b4c02b8a5b1171008e7fe86490739006601e8019000200ec29981d5002645dc4fb902f235600cc0328039150a00dc7af86b30d4e026401186211495008e353853303aa004c00290f7016609148dd837300463faa01dc01f002900ce00f8033242e335c4fb88888073007c008825b22ee3382019c03d0033430c00c811a805f15440eb802e801f)) (q (ReplayFast.packedGroup 3 0x4494457837f032a049c2378f450f86002c00788110026080c00c863b13522aa4039400f80060004003846f0dde14244578f450f86002c89281af000e00044fb803508de003c46c8011074e421a001c0030012006e05d902f1c3a006a001c0290006007e90b8050800727dc00f8e2f006a000a00fc00900a227dc00088e1003e190459e8035043237bc455401f8256235a008c8210021007613f8010803308ec00840139ea60042001c3eb0005004600088ce801b0004022400b852616bc3b187ed071200bc2eb400980022342003c02b0003000402c80088003000400f8011000e002c00f89f7001a009a005d1770013) (q (ReplayFast.packedGroup 1 0x2044149801d11c60e9c01240058002000c18a800b0012238c002802509da0052005c00b002e007a005c00111c2000c00380010dde1a2428487030e4a) (ReplayFast.packedGroup 0 0x1a002400d800111c2001c000800300160c548928195000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28902 : (runProg 6 (evenMask 217) (s28902,get4 s28902 0) p28902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h48 h76 h82 h86 h88 h90 h100 h102 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u48 (R u44 (R u36 Z2247 36) 44) 48)
  have u42 := (R u48 (R u44 (R u36 Z2253 36) 44) 48)
  have u60 := (R u48 (R u44 (R u36 Z2259 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2260 36) 44) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z977,(R Z5419 u90 90),Z977,Z977⟩,⟨(R u102 Z1900 102),Z6624,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2947 113),(R Z7410 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4823 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1183,Z5954,Z1183,Z1183⟩,⟨Z2113,(R Z6798 u88 88),Z2113,Z2113⟩,⟨(R u127 Z3164 127),Z7577,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4977 u12 12) u60 60) u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z6116 u88 88),Z1393,Z1393⟩,⟨(R u49 Z2524 49),Z6937,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z7768,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z722,(R Z5177 u42 42),Z722,Z722⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6386 u88 88),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2738 113),Z7115,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3595⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4308 u60 60) u86 86),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1010 82),(R Z5508 u60 60),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u102 Z1962 102),Z6710,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2997,(R Z7489 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u102 Z277 102),(R Z4884 u42 42),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1199,Z5992,Z1199,Z1199⟩,⟨Z2181,Z6822,Z2181,Z2181⟩,⟨Z3212,Z7649,Z3212,Z3212⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5011 u12 12) u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6234,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u49 Z2549 49),Z6973,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3378⟩,⟨⟨(R u79 Z750 79),Z5211,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1648,Z6442,Z1648,Z1648⟩,⟨Z2790,Z7135,Z2790,Z2790⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4750 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5585 u90 90),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2001 u47 47),Z6736,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3051 127),(R Z7513 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4923 u12 12) u76 76) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6032,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2313,Z6845,Z2313,Z2313⟩,⟨Z3229,Z7693,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z646 79),(R Z5057 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z6290,Z1496,Z1496⟩,⟨(R u113 Z2623 113),Z7007,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3500⟩,⟨⟨(R u79 Z792 79),(R Z5326 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1765,Z6522,Z1765,Z1765⟩,⟨(R u127 Z2850 127),(R Z7308 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R Z4784 u86 86),Z141,Z141⟩,⟨(R Z1101 u18 18),Z5751,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u36 Z2036 36),Z6775,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z3120 u108 108),(R Z7536 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z394,(R (R (R (R Z4950 u12 12) u60 60) u76 76) u86 86),Z394,Z394⟩,⟨Z1362,Z6072,Z1362,Z1362⟩,⟨Z2384,(R Z6887 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z7731,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z696,(R (R Z5108 u42 42) u90 90),Z696,Z696⟩,⟨Z1513,Z6346,Z1513,Z1513⟩,⟨Z2688,(R Z7083 u88 88),Z2688,Z2688⟩,Z3540⟩,⟨⟨Z943,(R Z5370 u86 86),Z943,Z943⟩,⟨(R u36 Z1828 36),Z6568,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2896,Z7359,Z2896,Z2896⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z988,(R Z5430 u90 90),Z988,Z988⟩,⟨Z1923,Z6640,Z1923,Z1923⟩,⟨(R u113 Z2956 113),Z7437,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4846,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,Z5966,Z1187,Z1187⟩,⟨Z2130,(R Z6803 u88 88),Z2130,Z2130⟩,⟨Z3177,Z7587,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4984 u12 12) u42 42) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,Z6124,Z1399,Z1399⟩,⟨(R u113 Z2528 113),(R Z6947 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7816,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),(R Z5192 u60 60),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6396 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z7119,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4689 u43 43),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1021 u88 88),(R Z5518 u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1966 102),Z6716,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z3008,(R Z7498 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u102 Z288 102),(R Z4896 u60 60),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1203,Z6000,Z1203,Z1203⟩,⟨(R Z2186 u108 108),Z6829,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3217,Z7665,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5036 u12 12) u42 42) u43 43) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1469,Z6244,Z1469,Z1469⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6983,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3397⟩,⟨⟨(R u79 Z754 79),Z5265,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1656 u88 88),Z6456,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2801 u86 86),Z7151,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4762 u43 43),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1078,Z5660,Z1078,Z1078⟩,⟨Z2007,Z6744,Z2007,Z2007⟩,⟨(R u127 Z3062 127),(R Z7520 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R (R (R Z4931 u12 12) u43 43) u76 76),Z353,Z353⟩,⟨Z1291,Z6044,Z1291,Z1291⟩,⟨Z2343,Z6853,Z2343,Z2343⟩,⟨(R u63 Z3238 63),Z7698,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5077 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,Z6298,Z1501,Z1501⟩,⟨(R u113 Z2634 113),Z7031,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5337 u86 86) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),Z6534,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2871,(R Z7317 u88 88),Z2871,Z2871⟩,Z3765⟩⟩,⟨⟨⟨Z179,(R Z4791 u86 86),Z179,Z179⟩,⟨Z1150,(R Z5822 u42 42),Z1150,Z1150⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z6779 u88 88),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z3124,(R Z7551 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4955 u12 12) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1367,Z6088,Z1367,Z1367⟩,⟨(R u102 Z2394 102),Z6894,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),Z7738,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z705,Z5127,Z705,Z705⟩,⟨Z1517,(R Z6356 u88 88),Z1517,Z1517⟩,⟨(R Z2696 u100 100),(R Z7091 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3547⟩,⟨⟨Z951,(R (R Z5395 u60 60) u86 86),Z951,Z951⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6576,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R Z2907 u88 88),Z7382,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4060 u12 12) u76 76) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z992 u18 18),Z5453,(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R u102 Z1954 102),Z6652,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2983,Z7443,Z2983,Z2983⟩⟩,⟨⟨Z261,(R Z4853 u43 43),Z261,Z261⟩,⟨Z1191,(R Z5976 u88 88),Z1191,Z1191⟩,⟨Z2135,Z6807,Z2135,Z2135⟩,⟨Z3196,Z7617,Z3196,Z3196⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4991 u12 12) u76 76),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1427,Z6136,Z1427,Z1427⟩,⟨(R u113 Z2537 113),(R Z6955 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,Z7832,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),(R Z5197 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6404,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2774 u38 38),Z7124,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4736 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R Z5531 u90 90),Z1032,Z1032⟩,⟨(R u102 Z1970 102),Z6721,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z3016 u90 90),(R Z7503 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4910 u12 12) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1248,Z6014,Z1248,Z1248⟩,⟨Z2230,Z6833,Z2230,Z2230⟩,⟨Z3221,Z7682,Z3221,Z3221⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5041 u12 12) u42 42) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1479,Z6252,Z1479,Z1479⟩,⟨(R u113 Z2575 113),Z6990,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3418⟩,⟨⟨(R u15 Z760 15),Z5311,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6488,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),Z7167,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4768 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1085,(R Z5707 u60 60),Z1085,Z1085⟩,⟨Z2016,Z6764,Z2016,Z2016⟩,⟨Z3101,(R Z7524 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z372,(R (R (R (R Z4938 u12 12) u76 76) u86 86) u90 90),Z372,Z372⟩,⟨Z1298,Z6054,Z1298,Z1298⟩,⟨Z2348,Z6867,Z2348,Z2348⟩,⟨(R u127 Z3249 127),Z7714,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R (R Z5086 u60 60) u86 86),Z671,Z671⟩,⟨Z1505,Z6310,Z1505,Z1505⟩,⟨Z2647,(R Z7054 u88 88),Z2647,Z2647⟩,Z3525⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z5349 u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6542,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2880,Z7341,Z2880,Z2880⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4798 u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1155,(R (R Z5840 u42 42) u43 43),Z1155,Z1155⟩,⟨(R u102 Z2059 102),Z6784,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3128 63),(R Z7563 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,(R (R (R Z4964 u12 12) u60 60) u76 76),Z406,Z406⟩,⟨Z1375,Z6096,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6918 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7751,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z714,Z5137,Z714,Z714⟩,⟨Z1529,(R Z6364 u88 88),Z1529,Z1529⟩,⟨Z2700,Z7095,Z2700,Z2700⟩,Z3575⟩,⟨⟨(R Z964 u81 81),(R (R (R Z5401 u42 42) u60 60) u86 86),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6594,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2911 u88 88),(R Z7398 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4115 u12 12) u60 60) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1000 82),(R Z5496 u43 43),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z1958 102),Z6690,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2990 u42 42),Z7451,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4876 u42 42),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1195,Z5984,Z1195,Z1195⟩,⟨Z2170,Z6818,Z2170,Z2170⟩,⟨Z3203,Z7641,Z3203,Z3203⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5004 u12 12) u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1442 u90 90),Z6156,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2543 49),Z6968,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3352⟩,⟨⟨(R u79 Z746 79),(R (R Z5206 u60 60) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1630,Z6412,Z1630,Z1630⟩,⟨(R Z2779 u38 38),Z7128,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4744 u12 12) u42 42) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1063,(R (R Z5559 u42 42) u90 90),Z1063,Z1063⟩,⟨(R u102 Z1975 102),Z6728,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z3036 63),(R Z7509 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4919 u12 12) u60 60) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1274,Z6022,Z1274,Z1274⟩,⟨(R Z2240 u108 108),Z6838,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3225,Z7687,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5050 u12 12) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,Z6280,Z1490,Z1490⟩,⟨(R u49 Z2597 49),Z6997,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3456⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5316 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6504,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2841 127),Z7172,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1092,(R (R Z5736 u42 42) u60 60),Z1092,Z1092⟩,⟨Z2028,Z6768,Z2028,Z2028⟩,⟨Z3112,(R Z7529 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z383,(R (R (R Z4944 u12 12) u76 76) u86 86),Z383,Z383⟩,⟨Z1307,Z6064,Z1307,Z1307⟩,⟨(R u102 Z2379 102),Z6880,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3253 127),Z7727,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,Z5091,Z690,Z690⟩,⟨Z1509,Z6334,Z1509,Z1509⟩,⟨Z2680,Z7067,Z2680,Z2680⟩,Z3531⟩,⟨⟨Z922,(R (R Z5361 u60 60) u86 86),Z922,Z922⟩,⟨(R u36 Z1824 36),Z6558,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2885,Z7350,Z2885,Z2885⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4811 u60 60),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R Z5851 u42 42),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6794 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3153 127),Z7567,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4971 u12 12) u76 76) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z6108,Z1388,Z1388⟩,⟨(R u49 Z2511 49),(R Z6932 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7764,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z718,(R Z5165 u42 42),Z718,Z718⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6374 u88 88),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2727 113),Z7110,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3589⟩,⟨⟨(R Z969 u81 81),(R (R Z5415 u60 60) u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1893 u38 38),Z6604,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7403 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z978,(R Z5420 u90 90),Z978,Z978⟩,⟨(R u102 Z1901 102),Z6628,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2952 113),Z7432,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4825 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1184,Z5956,Z1184,Z1184⟩,⟨Z2115,(R Z6799 u88 88),Z2115,Z2115⟩,⟨(R u127 Z3165 127),Z7581,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4978 u12 12) u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z6118,Z1394,Z1394⟩,⟨(R u113 Z2525 113),Z6943,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7779,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z723,(R Z5185 u60 60),Z723,Z723⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6390 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),Z7116,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3596⟩⟩,⟨⟨⟨Z35,(R Z4525 u42 42),Z35,Z35⟩,⟨(R u82 Z1011 82),(R Z5509 u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u102 Z1963 102),Z6712,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3002,(R Z7490 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u102 Z282 102),(R Z4886 u42 42),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1200,Z5994,Z1200,Z1200⟩,⟨Z2182,Z6826,Z2182,Z2182⟩,⟨Z3213,Z7650,Z3213,Z3213⟩⟩,⟨⟨Z512,(R (R (R Z5029 u12 12) u42 42) u76 76),Z512,Z512⟩,⟨Z1447,(R Z6238 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2568 113),Z6979,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3380⟩,⟨⟨(R u79 Z751 79),Z5219,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1653 u88 88),Z6450,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u102 Z2791 102),Z7136,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3670⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4752 u86 86),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5605,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2002 u47 47),Z6737,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3056 127),(R Z7515 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4924 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6038,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2319 u47 47),Z6846,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3232 63),Z7694,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5062,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z6292,Z1497,Z1497⟩,⟨(R u113 Z2624 113),Z7018,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3501⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5328 u86 86) u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1808,Z6526,Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R Z7309 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4785 u86 86) u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1102 u18 18),(R Z5752 u60 60),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u48 Z2038 48),Z6776,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3121 u108 108),(R Z7543 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z397,(R (R (R Z4951 u12 12) u76 76) u86 86),Z397,Z397⟩,⟨Z1363,Z6074,Z1363,Z1363⟩,⟨(R u102 Z2391 102),Z6889,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3258 127),Z7732,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z697,(R Z5112 u90 90),Z697,Z697⟩,⟨Z1514,(R Z6350 u88 88),Z1514,Z1514⟩,⟨Z2691,(R Z7084 u88 88),Z2691,Z2691⟩,Z3542⟩,⟨⟨Z948,(R (R Z5371 u60 60) u86 86),Z948,Z948⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6570,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2897,Z7360,Z2897,Z2897⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z989,Z5432,Z989,Z989⟩,⟨(R u102 Z1951 102),Z6642,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2958 113),Z7440,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4847 u60 60),Z244,Z244⟩,⟨Z1188,Z5968,Z1188,Z1188⟩,⟨Z2131,(R Z6804 u88 88),Z2131,Z2131⟩,⟨Z3188,Z7595,Z3188,Z3188⟩⟩,⟨⟨Z459,(R (R Z4988 u12 12) u76 76),Z459,Z459⟩,⟨Z1405,Z6126,Z1405,Z1405⟩,⟨(R u113 Z2530 113),(R Z6948 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,Z7828,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),(R Z5193 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6398 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2750,Z7120,Z2750,Z2750⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4721 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5521 u90 90),Z1023,Z1023⟩,⟨(R u102 Z1967 102),(R Z6717 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z3013 u90 90),(R Z7499 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4901 u60 60),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1205,Z6002,Z1205,Z1205⟩,⟨Z2187,Z6830,Z2187,Z2187⟩,⟨Z3218,Z7670,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5037 u12 12) u42 42) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,Z6246,Z1470,Z1470⟩,⟨(R u113 Z2572 113),Z6984,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3399⟩,⟨⟨(R u79 Z755 79),(R Z5266 u60 60),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1657 u88 88),Z6460,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2806,Z7154,Z2806,Z2806⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4765,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1079,Z5662,Z1079,Z1079⟩,⟨Z2009,Z6745,Z2009,Z2009⟩,⟨(R u127 Z3063 127),(R Z7521 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z365,(R (R Z4934 u12 12) u76 76),Z365,Z365⟩,⟨Z1292,(R Z6046 u88 88),Z1292,Z1292⟩,⟨Z2344,Z6854,Z2344,Z2344⟩,⟨(R u63 Z3241 63),Z7702,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5081 u42 42) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,Z6302,Z1502,Z1502⟩,⟨(R u113 Z2635 113),Z7034,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3519⟩,⟨⟨(R u82 Z906 82),(R (R Z5339 u86 86) u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1815 u100 100),Z6536,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2872,(R Z7319 u88 88),Z2872,Z2872⟩,Z3769⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4792 u42 42) u86 86),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1151,(R Z5835 u60 60),Z1151,Z1151⟩,⟨(R u48 (R u36 Z2048 36) 48),Z6781,(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨(R u63 Z3125 63),(R Z7555 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4959 u12 12) u42 42) u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1369,Z6090,Z1369,Z1369⟩,⟨(R Z2397 u112 112),Z6898,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3263 127),Z7739,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,(R Z5131 u42 42),Z708,Z708⟩,⟨Z1518,(R Z6358 u88 88),Z1518,Z1518⟩,⟨(R Z2697 u100 100),(R Z7092 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3553⟩,⟨⟨Z952,(R (R (R Z5397 u42 42) u43 43) u86 86),Z952,Z952⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6580,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R Z2908 u88 88),Z7392,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4095 u12 12) u42 42) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z996 u18 18),Z5461,(R Z996 u18 18),(R Z996 u18 18)⟩,⟨(R u102 Z1955 102),Z6660,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2986 u42 42) u60 60),Z7444,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨Z268,Z4856,Z268,Z268⟩,⟨Z1192,Z5978,Z1192,Z1192⟩,⟨Z2167,Z6815,Z2167,Z2167⟩,⟨Z3197,Z7630,Z3197,Z3197⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4995 u12 12) u42 42) u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1429,Z6140,Z1429,Z1429⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6956 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3325,Z7850,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5201 u42 42) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1606,Z6406,Z1606,Z1606⟩,⟨(R Z2776 u38 38),Z7125,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4737 u12 12) u76 76) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R (R Z5535 u42 42) u90 90),Z1044,Z1044⟩,⟨(R u102 Z1971 102),Z6722,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z3017 u90 90),(R Z7504 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4914 u12 12) u42 42) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,Z6016,Z1259,Z1259⟩,⟨(R Z2236 u108 108),Z6835,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3222,Z7683,Z3222,Z3222⟩⟩,⟨⟨Z618,(R (R (R Z5044 u12 12) u43 43) u76 76),Z618,Z618⟩,⟨Z1480,Z6254,Z1480,Z1480⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6991,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3420⟩,⟨⟨(R u15 Z761 15),(R (R Z5313 u86 86) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6492,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2834 127),Z7169,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1086,(R Z5725 u42 42),Z1086,Z1086⟩,⟨Z2024,(R Z6765 u88 88),Z2024,Z2024⟩,⟨Z3106,(R Z7525 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z377,(R (R (R Z4939 u12 12) u76 76) u86 86),Z377,Z377⟩,⟨Z1300,Z6056,Z1300,Z1300⟩,⟨(R u48 Z2351 48),Z6868,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3250 127),Z7715,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z682,(R Z5087 u86 86),Z682,Z682⟩,⟨Z1506,Z6314,Z1506,Z1506⟩,⟨(R u36 Z2666 36),Z7056,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3527⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5352 u86 86),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1821 36),Z6544,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2882,Z7343,Z2882,Z2882⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4800,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1167,(R Z5844 u42 42),Z1167,Z1167⟩,⟨(R u102 Z2060 102),Z6790,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3140 63),(R Z7564 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4966 u12 12) u76 76) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,Z6098,Z1376,Z1376⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6921,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨(R u63 Z3268 63),Z7752,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z715,(R Z5141 u42 42),Z715,Z715⟩,⟨Z1530,(R Z6366 u88 88),Z1530,Z1530⟩,⟨(R u49 Z2706 49),Z7096,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3577⟩,⟨⟨(R Z965 u81 81),(R (R Z5402 u42 42) u86 86),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u36 Z1837 36),Z6596,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2912,(R Z7399 u88 88),Z2912,Z2912⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4116 u12 12) u60 60) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,Z5502,Z1004,Z1004⟩,⟨(R u102 Z1959 102),Z6696,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2991 u42 42) u60 60),Z7458,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R Z272 u38 38),Z4880,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1196,Z5986,Z1196,Z1196⟩,⟨Z2171,Z6819,Z2171,Z2171⟩,⟨Z3208,Z7642,Z3208,Z3208⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5005 u12 12) u42 42) u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6158,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2544 49),Z6969,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3372⟩,⟨⟨(R u79 Z747 79),(R Z5207 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1631,Z6416,Z1631,Z1631⟩,⟨Z2781,Z7130,Z2781,Z2781⟩,Z3641⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4745 u12 12) u43 43) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1064,(R (R Z5567 u42 42) u90 90),Z1064,Z1064⟩,⟨(R u102 Z1976 102),Z6729,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u127 Z3045 127),(R Z7510 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4920 u12 12) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,Z6024,Z1280,Z1280⟩,⟨Z2241,Z6839,Z2241,Z2241⟩,⟨Z3226,Z7688,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5054 u12 12) u60 60) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1491,Z6282,Z1491,Z1491⟩,⟨(R u49 Z2598 49),Z6998,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3458⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5320 u42 42) u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1712,Z6508,Z1712,Z1712⟩,⟨(R u127 Z2846 127),(R Z7293 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4781,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,(R Z5737 u42 42),Z1096,Z1096⟩,⟨Z2029,Z6769,Z2029,Z2029⟩,⟨Z3115,(R Z7530 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z386,(R (R (R (R Z4945 u12 12) u42 42) u76 76) u86 86),Z386,Z386⟩,⟨(R Z1310 u18 18),Z6066,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2381,Z6881,Z2381,Z2381⟩,⟨(R u127 Z3254 127),Z7728,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R Z5100 u60 60),Z691,Z691⟩,⟨Z1510,Z6338,Z1510,Z1510⟩,⟨Z2682,(R Z7068 u88 88),Z2682,Z2682⟩,Z3536⟩,⟨⟨Z939,(R Z5362 u86 86),Z939,Z939⟩,⟨(R u36 Z1825 36),Z6562,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2886,Z7351,Z2886,Z2886⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4813 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1177 u88 88),(R (R Z5855 u43 43) u60 60),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2108 u42 42),(R Z6795 u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3154 127),Z7571,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z4972 u12 12) u42 42) u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z6110,Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z6933,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),Z7765,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z719,(R Z5170 u60 60),Z719,Z719⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6376 u88 88),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2731 113),Z7111,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3591⟩,⟨⟨Z970,(R Z5416 u86 86),Z970,Z970⟩,⟨(R Z1894 u38 38),Z6608,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2940 113),(R Z7407 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R (R Z5424 u42 42) u90 90),Z980,Z980⟩,⟨(R u102 Z1905 102),Z6632,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2953 113),Z7434,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4827,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1185,Z5958,Z1185,Z1185⟩,⟨Z2116,(R Z6800 u88 88),Z2116,Z2116⟩,⟨(R u127 Z3166 127),Z7584,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4980 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,Z6120,Z1395,Z1395⟩,⟨(R u113 Z2526 113),Z6944,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),Z7791,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5190 u60 60),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6392 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),Z7117,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4527 u42 42),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1012 82),(R Z5510 u90 90),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z1964 102),Z6713,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z3003,(R Z7491 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z284,(R (R Z4887 u42 42) u60 60),Z284,Z284⟩,⟨Z1201,Z5996,Z1201,Z1201⟩,⟨(R Z2183 u108 108),Z6827,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3214,Z7657,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5033 u12 12) u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1452,(R Z6240 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2569 113),Z6980,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3392⟩,⟨⟨(R u79 Z752 79),(R Z5222 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1654 u88 88),Z6452,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u102 Z2793 102),Z7142,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3680⟩⟩,⟨⟨⟨Z88,Z4757,Z88,Z88⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5636 u42 42) u60 60),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2004,Z6738,Z2004,Z2004⟩,⟨(R u127 Z3057 127),(R Z7518 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4926 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1287 u81 81),Z6040,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2338,Z6849,Z2338,Z2338⟩,⟨(R u63 Z3234 63),Z7695,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5074 u86 86) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z6294 u88 88),Z1499,Z1499⟩,⟨(R u113 Z2632 113),Z7019,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3508⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5329 u86 86) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1812 u100 100),Z6528,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2855,(R Z7310 u88 88),Z2855,Z2855⟩,Z3763⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4787 u86 86),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,(R Z5818 u42 42),Z1129,Z1129⟩,⟨(R u48 Z2039 48),Z6777,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3122 u108 108),(R Z7549 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4952 u12 12) u76 76) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,Z6076,Z1364,Z1364⟩,⟨(R u102 Z2392 102),Z6890,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3259 127),Z7734,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,(R Z5114 u90 90),Z702,Z702⟩,⟨Z1515,(R Z6352 u88 88),Z1515,Z1515⟩,⟨(R Z2694 u100 100),(R Z7085 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3543⟩,⟨⟨Z949,(R Z5372 u86 86),Z949,Z949⟩,⟨(R u36 Z1830 36),Z6572,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2899,Z7374,Z2899,Z2899⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,Z5440,Z990,Z990⟩,⟨(R u102 Z1952 102),Z6646,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2965,Z7441,Z2965,Z2965⟩⟩,⟨⟨Z247,Z4848,Z247,Z247⟩,⟨Z1189,Z5970,Z1189,Z1189⟩,⟨Z2133,(R Z6805 u88 88),Z2133,Z2133⟩,⟨Z3194,Z7596,Z3194,Z3194⟩⟩,⟨⟨Z465,(R (R (R Z4989 u12 12) u60 60) u76 76),Z465,Z465⟩,⟨(R (R Z1418 u12 12) u60 60),Z6128,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u113 Z2531 113),(R Z6949 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,Z7830,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5194 u86 86) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6400 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,Z7121,Z2753,Z2753⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4734 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z5525 u42 42) u90 90),Z1025,Z1025⟩,⟨(R u102 Z1968 102),Z6719,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3014 u90 90),(R Z7501 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z294 u86 86),Z4902,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1235,Z6004,Z1235,Z1235⟩,⟨(R Z2188 u108 108),Z6831,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3219,Z7671,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5039 u12 12) u42 42) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,Z6248,Z1471,Z1471⟩,⟨(R u113 Z2573 113),Z6985,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3412⟩,⟨⟨(R u79 Z757 79),Z5267,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6464,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),Z7156,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4766 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1080,(R Z5705 u60 60),Z1080,Z1080⟩,⟨Z2010,Z6746,Z2010,Z2010⟩,⟨Z3068,(R Z7522 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z366,(R (R (R Z4935 u12 12) u60 60) u76 76),Z366,Z366⟩,⟨Z1294,(R Z6048 u88 88),Z1294,Z1294⟩,⟨Z2345,Z6861,Z2345,Z2345⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7703,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5083 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1503,Z6304,Z1503,Z1503⟩,⟨(R u113 Z2636 113),Z7035,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3521⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5340 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z1817,Z6538,Z1817,Z1817⟩,⟨Z2875,Z7329,Z2875,Z2875⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4796 u86 86),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1153,Z5836,Z1153,Z1153⟩,⟨(R u36 Z2049 36),Z6782,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3126 63),(R Z7561 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4960 u12 12) u43 43) u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1370,Z6092,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6899,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z7746,Z3264,Z3264⟩⟩,⟨⟨Z709,Z5135,Z709,Z709⟩,⟨Z1519,(R Z6360 u88 88),Z1519,Z1519⟩,⟨(R Z2698 u100 100),(R Z7093 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3560⟩,⟨⟨Z960,(R (R Z5398 u42 42) u86 86),Z960,Z960⟩,⟨(R u36 Z1834 36),Z6588,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2909 u88 88),Z7395,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4096 u12 12) u42 42) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z998 82),(R Z5462 u60 60),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z1956 102),Z6668,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2988 u42 42) u60 60),Z7446,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4857 u60 60),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1193,Z5980,Z1193,Z1193⟩,⟨Z2168,Z6816,Z2168,Z2168⟩,⟨Z3200,Z7631,Z3200,Z3200⟩⟩,⟨⟨Z492,(R (R (R Z5000 u12 12) u60 60) u76 76),Z492,Z492⟩,⟨Z1438,Z6144,Z1438,Z1438⟩,⟨Z2541,(R Z6957 u88 88),Z2541,Z2541⟩,⟨Z3326,Z7852,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),(R Z5203 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1617,Z6408,Z1617,Z1617⟩,⟨(R Z2777 u38 38),Z7126,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3635⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4738 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1046,(R Z5539 u90 90),Z1046,Z1046⟩,⟨(R u102 Z1972 102),Z6724,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z3018,(R Z7505 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4916 u12 12) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,Z6018,Z1260,Z1260⟩,⟨(R Z2237 u108 108),Z6836,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3223,Z7685,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R (R Z5045 u12 12) u43 43) u60 60) u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1481,Z6256,Z1481,Z1481⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6992,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3452⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5314 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),Z7170,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4770 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1090,(R Z5733 u42 42),Z1090,Z1090⟩,⟨Z2025,Z6766,Z2025,Z2025⟩,⟨Z3108,(R Z7527 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z378,(R (R (R Z4940 u12 12) u76 76) u86 86),Z378,Z378⟩,⟨Z1301,Z6060,Z1301,Z1301⟩,⟨(R u48 Z2352 48),Z6878,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3251 127),Z7716,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R Z5088 u90 90),Z688,Z688⟩,⟨Z1507,Z6318,Z1507,Z1507⟩,⟨(R Z2669 u60 60),Z7057,(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3528⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z5356 u42 42) u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u36 Z1822 36),Z6548,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2883,Z7346,Z2883,Z2883⟩,Z3799⟩⟩,⟨⟨⟨Z194,Z4802,Z194,Z194⟩,⟨Z1168,(R Z5846 u42 42),Z1168,Z1168⟩,⟨Z2066,Z6791,Z2066,Z2066⟩,⟨(R u127 Z3151 127),(R Z7565 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4967 u12 12) u76 76) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,Z6100,Z1381,Z1381⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6929,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7753,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z716,Z5145,Z716,Z716⟩,⟨Z1536,(R Z6370 u88 88),Z1536,Z1536⟩,⟨(R u49 Z2707 49),Z7107,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3581⟩,⟨⟨(R Z966 u81 81),(R (R Z5410 u60 60) u86 86),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6600,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2920 49),(R Z7400 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4161 u42 42),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,(R Z5506 u60 60),Z1005,Z1005⟩,⟨(R u102 Z1960 102),Z6700,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2992,Z7472,Z2992,Z2992⟩⟩,⟨⟨(R Z273 u38 38),(R Z4881 u60 60),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1197,Z5988,Z1197,Z1197⟩,⟨Z2179,Z6820,Z2179,Z2179⟩,⟨Z3210,Z7643,Z3210,Z3210⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5009 u12 12) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6164,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2546 49),Z6971,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3373⟩,⟨⟨(R u79 Z748 79),(R Z5208 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1644,Z6436,Z1644,Z1644⟩,⟨(R u102 Z2782 102),Z7133,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4748 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,(R (R Z5569 u42 42) u90 90),Z1065,Z1065⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,⟨(R u127 Z3049 127),(R Z7511 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4921 u12 12) u76 76) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6028,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2295,Z6841,Z2295,Z2295⟩,⟨Z3227,Z7689,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5055 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z6284,Z1494,Z1494⟩,⟨(R u113 Z2621 113),Z6999,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3460⟩,⟨⟨(R u79 Z786 79),(R Z5324 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6512,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2847 127),Z7304,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4782 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1097 u18 18),Z5746,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2030,Z6771,Z2030,Z2030⟩,⟨(R Z3118 u108 108),(R Z7532 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z390,(R (R (R (R Z4946 u12 12) u43 43) u76 76) u86 86),Z390,Z390⟩,⟨Z1341,Z6068,Z1341,Z1341⟩,⟨(R u102 Z2382 102),Z6882,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3255 127),Z7729,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,(R Z5103 u90 90),Z694,Z694⟩,⟨Z1511,Z6340,Z1511,Z1511⟩,⟨Z2684,Z7071,Z2684,Z2684⟩,Z3538⟩,⟨⟨Z940,(R Z5365 u86 86),Z940,Z940⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6564,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2888,Z7352,Z2888,Z2888⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4815 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),Z5867,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2110,(R Z6796 u88 88),Z2110,Z2110⟩,⟨(R u127 Z3162 127),Z7575,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4973 u12 12) u43 43) u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z6112,Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6935,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z7766,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z720,(R (R Z5172 u42 42) u43 43),Z720,Z720⟩,⟨(R Z1549 u90 90),(R Z6378 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2732 113),Z7112,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3593⟩,⟨⟨Z975,(R (R Z5417 u60 60) u86 86),Z975,Z975⟩,⟨(R Z1896 u38 38),Z6616,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2943 113),(R Z7408 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z987,(R Z5428 u90 90),Z987,Z987⟩,⟨(R u102 Z1906 102),Z6638,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2955 113),Z7436,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4835,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1186,Z5960,Z1186,Z1186⟩,⟨Z2122,(R Z6802 u88 88),Z2122,Z2122⟩,⟨Z3175,Z7586,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4983 u12 12) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1396,Z6122,Z1396,Z1396⟩,⟨(R u113 Z2527 113),(R Z6946 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),Z7794,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z727 15),Z5191,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6394 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z7118,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4661 u42 42),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1016,(R (R Z5515 u43 43) u90 90),Z1016,Z1016⟩,⟨(R u102 Z1965 102),Z6715,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3005,(R Z7494 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u102 Z286 102),(R Z4888 u42 42),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1202,Z5998,Z1202,Z1202⟩,⟨(R Z2184 u108 108),Z6828,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3216,Z7664,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z5034 u12 12) u60 60) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1468,Z6242,Z1468,Z1468⟩,⟨(R u113 Z2570 113),Z6982,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3395⟩,⟨⟨(R u79 Z753 79),Z5236,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1655,Z6454,Z1655,Z1655⟩,⟨(R u102 Z2796 102),Z7144,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4761 u42 42),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1075 u81 81),(R Z5656 u42 42),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2006,Z6739,Z2006,Z2006⟩,⟨(R u127 Z3061 127),(R Z7519 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,(R (R (R Z4930 u12 12) u42 42) u76 76),Z349,Z349⟩,⟨Z1289,Z6042,Z1289,Z1289⟩,⟨Z2342,Z6852,Z2342,Z2342⟩,⟨(R u63 Z3237 63),Z7696,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5076 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R Z6296 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2633 113),Z7020,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3510⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5333 u42 42) u86 86) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),Z6532,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2859,(R Z7313 u88 88),Z2859,Z2859⟩,Z3764⟩⟩,⟨⟨⟨Z173,(R Z4788 u86 86),Z173,Z173⟩,⟨Z1130,(R Z5820 u42 42),Z1130,Z1130⟩,⟨Z2040,Z6778,Z2040,Z2040⟩,⟨(R Z3123 u108 108),(R Z7550 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z401,(R (R Z4953 u12 12) u76 76),Z401,Z401⟩,⟨Z1366,Z6080,Z1366,Z1366⟩,⟨Z2393,Z6891,Z2393,Z2393⟩,⟨(R u127 Z3260 127),Z7737,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z703,(R Z5120 u42 42),Z703,Z703⟩,⟨Z1516,(R Z6354 u88 88),Z1516,Z1516⟩,⟨Z2695,(R Z7088 u88 88),Z2695,Z2695⟩,Z3546⟩,⟨⟨Z950,(R Z5394 u86 86),Z950,Z950⟩,⟨(R u36 Z1831 36),Z6574,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2906,Z7381,Z2906,Z2906⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z991 u18 18),Z5443,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨(R u102 Z1953 102),Z6648,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2972,Z7442,Z2972,Z2972⟩⟩,⟨⟨Z259,(R Z4852 u42 42),Z259,Z259⟩,⟨Z1190,(R Z5974 u88 88),Z1190,Z1190⟩,⟨Z2134,Z6806,Z2134,Z2134⟩,⟨Z3195,Z7616,Z3195,Z3195⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4990 u12 12) u76 76),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1425,Z6132,Z1425,Z1425⟩,⟨(R u113 Z2534 113),(R Z6950 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3321,Z7831,Z3321,Z3321⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5196 u86 86),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6402,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,Z7122,Z2768,Z2768⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4735 u12 12) u76 76) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,(R Z5529 u90 90),Z1031,Z1031⟩,⟨(R u102 Z1969 102),Z6720,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z3015 u90 90),(R Z7502 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4905 u12 12) u76 76) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,Z6008,Z1236,Z1236⟩,⟨Z2229,Z6832,Z2229,Z2229⟩,⟨Z3220,Z7672,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5040 u12 12) u42 42) u60 60) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,Z6250,Z1478,Z1478⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6989,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3417⟩,⟨⟨Z758,(R Z5310 u60 60),Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6486,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2815 63),Z7157,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1084,Z5706,Z1084,Z1084⟩,⟨Z2015,Z6747,Z2015,Z2015⟩,⟨Z3099,(R Z7523 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z369,(R (R (R Z4937 u12 12) u76 76) u86 86),Z369,Z369⟩,⟨Z1295,Z6052,Z1295,Z1295⟩,⟨Z2347,Z6866,Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z7709,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5085 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1504,Z6306,Z1504,Z1504⟩,⟨Z2645,Z7036,Z2645,Z2645⟩,Z3524⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z5341 u86 86),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u36 Z1819 36),Z6540,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2878,Z7340,Z2878,Z2878⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4797 u60 60) u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1154,(R (R Z5838 u42 42) u43 43),Z1154,Z1154⟩,⟨(R u48 Z2050 48),Z6783,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u63 Z3127 63),(R Z7562 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4963 u12 12) u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1371,Z6094,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6900,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z7750,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z711,(R Z5136 u60 60),Z711,Z711⟩,⟨Z1520,(R Z6362 u88 88),Z1520,Z1520⟩,⟨(R Z2699 u100 100),(R Z7094 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3566⟩,⟨⟨Z961,(R (R Z5400 u42 42) u86 86),Z961,Z961⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6590,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2910 u88 88),Z7396,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4113 u12 12) u60 60) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z999 82),Z5463,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1957 102),Z6672,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2989 u42 42) u60 60),Z7450,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R Z270 u38 38),Z4858,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1194,Z5982,Z1194,Z1194⟩,⟨Z2169,Z6817,Z2169,Z2169⟩,⟨Z3201,Z7636,Z3201,Z3201⟩⟩,⟨⟨Z503,(R (R Z5001 u12 12) u76 76),Z503,Z503⟩,⟨(R (R Z1441 u76 76) u90 90),Z6148,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2542 49),(R Z6958 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3327⟩,⟨⟨(R u79 Z745 79),(R Z5205 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,Z6410,Z1629,Z1629⟩,⟨(R Z2778 u38 38),Z7127,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4740 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1048,(R Z5541 u90 90),Z1048,Z1048⟩,⟨(R u102 Z1973 102),Z6727,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u63 Z3031 63),(R Z7508 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4918 u12 12) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,Z6020,Z1273,Z1273⟩,⟨(R Z2238 u108 108),Z6837,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3224,Z7686,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5049 u12 12) u60 60) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1482,Z6260,Z1482,Z1482⟩,⟨Z2594,Z6994,Z2594,Z2594⟩,Z3455⟩,⟨⟨(R u15 Z766 15),(R Z5315 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6496,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),Z7171,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4771,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1091,(R Z5735 u42 42),Z1091,Z1091⟩,⟨Z2027,Z6767,Z2027,Z2027⟩,⟨Z3110,(R Z7528 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z380,(R (R (R Z4941 u12 12) u76 76) u86 86),Z380,Z380⟩,⟨Z1304,Z6062,Z1304,Z1304⟩,⟨(R u48 Z2364 48),Z6879,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3252 127),Z7717,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,Z5090,Z689,Z689⟩,⟨Z1508,Z6322,Z1508,Z1508⟩,⟨Z2678,Z7065,Z2678,Z2678⟩,Z3530⟩,⟨⟨Z917,(R Z5360 u86 86),Z917,Z917⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6556,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2884,Z7349,Z2884,Z2884⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4810,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,(R (R Z5850 u42 42) u60 60),Z1171,Z1171⟩,⟨(R u102 Z2072 102),(R Z6793 u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3152 127),(R Z7566 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4968 u12 12) u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,Z6106,Z1382,Z1382⟩,⟨(R u49 Z2510 49),Z6930,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3273 63),Z7763,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z717,Z5147,Z717,Z717⟩,⟨Z1542,(R Z6372 u88 88),Z1542,Z1542⟩,⟨(R u49 Z2719 49),Z7108,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3586⟩,⟨⟨(R Z967 u81 81),(R Z5411 u86 86),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1871,Z6602,Z1871,Z1871⟩,⟨(R u49 Z2921 49),(R Z7401 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4163 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1006,Z5507,Z1006,Z1006⟩,⟨(R u102 Z1961 102),Z6702,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2994,Z7486,Z2994,Z2994⟩⟩,⟨⟨Z275,Z4882,Z275,Z275⟩,⟨Z1198,Z5990,Z1198,Z1198⟩,⟨Z2180,Z6821,Z2180,Z2180⟩,⟨Z3211,Z7645,Z3211,Z3211⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5010 u12 12) u60 60) u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1445 u76 76),Z6168,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2547 49),Z6972,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3375⟩,⟨⟨(R u79 Z749 79),Z5209,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1645,Z6438,Z1645,Z1645⟩,⟨(R u102 Z2787 102),Z7134,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3665⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4749 u12 12) u60 60) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5571 u42 42) u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1978,(R Z6734 u88 88),Z1978,Z1978⟩,⟨(R u127 Z3050 127),(R Z7512 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4922 u12 12) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6030,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2300,Z6844,Z2300,Z2300⟩,⟨Z3228,Z7690,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5056 u12 12) u60 60) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z6286,Z1495,Z1495⟩,⟨(R u113 Z2622 113),Z7006,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3498⟩,⟨⟨(R u79 Z787 79),(R (R Z5325 u60 60) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1762 u100 100),Z6520,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u127 Z2849 127),(R Z7307 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩⟩,⟨⟨⟨Z139,Z4783,Z139,Z139⟩,⟨(R Z1098 u18 18),(R Z5750 u60 60),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u48 (R u36 Z2035 36) 48),Z6772,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨Z3119,(R Z7535 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z392,(R (R (R Z4949 u12 12) u76 76) u86 86),Z392,Z392⟩,⟨Z1343,Z6070,Z1343,Z1343⟩,⟨(R u102 Z2383 102),Z6883,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3256 127),Z7730,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R Z5104 u90 90),Z695,Z695⟩,⟨Z1512,Z6342,Z1512,Z1512⟩,⟨Z2686,(R Z7082 u88 88),Z2686,Z2686⟩,Z3539⟩,⟨⟨Z941,(R (R Z5366 u42 42) u86 86),Z941,Z941⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6566,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2891,Z7355,Z2891,Z2891⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4819 u42 42) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1180 u88 88),(R Z5872 u60 60),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2112,(R Z6797 u88 88),Z2112,Z2112⟩,⟨(R u127 Z3163 127),Z7576,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4976 u12 12) u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R Z6114 u88 88),Z1392,Z1392⟩,⟨(R u49 Z2518 49),Z6936,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),Z7767,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z721,(R Z5173 u42 42),Z721,Z721⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6380 u88 88),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2733 113),Z7114,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3594⟩,⟨⟨Z976,(R Z5418 u90 90),Z976,Z976⟩,⟨(R u102 Z1899 102),Z6618,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2946 113),(R Z7409 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28902 ok28902)
