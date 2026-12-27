import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s29921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342681) (lf 882798990016774186) (lf 57349)) (node (lf 1237135) (lf 85765396987932) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511682) (lf 9298023804341949300790) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 990906273606893648) (lf 15638257831) (lf 15638257831))) (node (node (lf 756683911430455428) (lf 963849490866044944) (lf 990902974870536240) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 954855485616783400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412305) (lf 9298167925027583557696) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 9002812823478508863496) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398537) (lf 8043708236831480463376) (lf 7453367414664683094076) (lf 44533509398537)) (node (lf 33538930286643) (lf 1116994970222805036) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269653364932) (lf 8043735292514105196622) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104127525053) (lf 7231970430594467725324) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 18143619751945) (lf 1008906378532012056) (lf 18143619751945) (lf 18143619751945)) (node (lf 103366643761306) (lf 1008901980485681198) (lf 103366643761306) (lf 103366643761306)) (node (lf 123709890977949) (lf 1098955282677751820) (lf 123709890977949) (lf 123709890977949)) (node (lf 3309867) (lf 7748479269057321205780) (lf 3309867) (lf 3309867)))) (node (node (node (lf 873778601320824964) (lf 3228003) (lf 7453331375972059414570) (lf 873778601320824964)) (node (lf 15100813457) (lf 85767007666204) (lf 15100813457) (lf 15100813457)) (node (lf 99740291179273090748661770) (lf 8265006138411358617658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080992019110461608) (lf 6272523563778688778248) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624270987) (lf 79168327221264) (lf 1099008059235991600) (lf 13624270987)) (node (lf 33538393350157) (lf 100066832859176) (lf 33538393350157) (lf 33538393350157)) (node (lf 1080987069898670224) (lf 131955220676686) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 112434676543674628493180980) (lf 7674755336560062316552) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155233928) (lf 954848888546885656) (lf 8707854098070271393852) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 16107044908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167513) (lf 9150593983432754987092) (lf 5839167513) (lf 5839167513)) (node (lf 1974465) (lf 8707773006888699510796) (lf 1974465) (lf 1974465))) (node (node (lf 14698111115) (lf 622616) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 12214255668) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 990883183862710310) (lf 778319) (lf 778319)) (node (lf 3359035) (lf 8707800032884510294036) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 1044932977064558640) (lf 13221666949)) (node (lf 96218610196615) (lf 9298023790048298139676) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928551710789) (lf 117660629778496) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 8559955857719852957704) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720907) (lf 8855220860888101011472) (lf 9002920932959310135346) (lf 86321394720907)) (node (lf 35737416622125) (lf 95661001654316) (lf 35737416622125) (lf 35737416622125)) (node (lf 8929206032956583854226) (lf 136354072559706) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121131113) (lf 8707529812508821061644) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161240211) (lf 360472) (lf 8560280149878373056580) (lf 14161240211)) (node (lf 66524816023607) (lf 1135023662652096556) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 9298240000213807661152) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 6789167512429386874900) (lf 3293449) (lf 3293449))) (node (node (lf 103914386186389) (lf 138546787221528) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 1116998268757737524) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1098976173398679602) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 801731996492890150) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13356032135) (lf 3416479) (lf 936852081955274800) (lf 13356032135)) (node (lf 31339370061833) (lf 7896134290838605381660) (lf 31339370061833) (lf 31339370061833)) (node (lf 1695823) (lf 9298086860234290741312) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 6789167505832317108232) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 105562780467216) (lf 8707746009480191049784) (lf 11745239183)) (node (lf 62126769446953) (lf 117653515960364) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704818709) (lf 1080980466318344268) (lf 5704818709) (lf 5704818709)) (node (lf 68727329366077) (lf 909804095509233676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 117108525670533) (lf 1116988373152940056) (lf 8707854109065387671632) (lf 117108525670533)) (node (lf 136901614297257) (lf 1008901980485484590) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718605853) (lf 1098953083654496264) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440925) (lf 7674647256766074994708) (lf 3440925) (lf 3440925))) (node (node (lf 8117414155484147122316) (lf 1008926169741606936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 1080977167783411764) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 990899676537126980) (lf 15638241477) (lf 15638241477)) (node (lf 3490127) (lf 7305757421183091310630) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548869) (lf 3244381) (lf 1062942977795948586) (lf 548869)) (node (lf 4362346525) (lf 954848888547016732) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 131953610063926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 990907373118521426) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 6420169578360718196752) (lf 1044949469739221040) (lf 1138699)) (node (lf 129205167055019) (lf 7084333443002902364200) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 13825065036) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 7231970428395444469768) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849055752) (lf 8855401004873196158992) (lf 8707746011679214305340) (lf 82209907429036952849055752)) (node (lf 64325524299827) (lf 927847081589604396) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002017000365523092) (lf 8265105228598277226574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007711) (lf 8560136003903971360780) (lf 1007711) (lf 1007711))) (node (node (lf 3825410057) (lf 864793387331960856) (lf 3825410057) (lf 3825410057)) (node (lf 35738222026797) (lf 8265069182209072152622) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218709) (lf 846758098034458644) (lf 139103322218709) (lf 139103322218709)) (node (lf 3211569) (lf 9002857866071852417044) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 9002857878166480322602) (lf 4630585349)) (node (lf 15369314437) (lf 1134992876326256668) (lf 15369314437) (lf 15369314437)) (node (lf 120410416439435) (lf 116560715481146) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925227) (lf 7231754255613330292744) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 79169937834000) (lf 8707691962986127622194) (lf 7453250302387237781643)) (node (lf 11068532865974057410572) (lf 8855301938875533361192) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 102157552558725185994768402) (lf 119860995244116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664576213) (lf 8707800026287440527368) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1812111379) (lf 92361929850904) (lf 7674755369545411149892) (lf 1812111379)) (node (lf 101717107859607) (lf 116553870311468) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967253) (lf 8265123247394833252438) (lf 8120967253) (lf 8120967253)) (node (lf 3195139) (lf 8707854071681992327180) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 14630469656) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810925) (lf 1116992771199516724) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305041) (lf 1062942977796333610) (lf 15101305041) (lf 15101305041)) (node (lf 3375425) (lf 8707809040083765051412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 882806686598234160) (lf 1543577607)) (node (lf 819750800968704134) (lf 117658213859356) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 59928551710733) (lf 138551351017536) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 747672308155727880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 79174300680324) (lf 864770297587728400) (lf 9003056040948131495986) (lf 79174300680324)) (node (lf 26941189333009) (lf 954858784151683116) (lf 26941189333009) (lf 26941189333009)) (node (lf 7852433491) (lf 138553498501216) (lf 7852433491) (lf 7852433491)) (node (lf 13872496543863466164280) (lf 6936723446222775697420) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15944596496403) (lf 123151745122328) (lf 9003056050843736145988) (lf 15944596496403)) (node (lf 35737953542185) (lf 1008926169741606956) (lf 35737953542185) (lf 35737953542185)) (node (lf 120960977617098) (lf 666607518017028104) (lf 120960977617098) (lf 120960977617098)) (node (lf 3326221) (lf 828743699055116308) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 1008919572671741976) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222010417) (lf 14227767348) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 990893079467360312) (lf 1990891) (lf 1990891)) (node (lf 3260743) (lf 891803990382477350) (lf 3260743) (lf 3260743)))) (node (node (node (lf 22541666164743) (lf 3383707) (lf 1062952873400696880) (lf 22541666164743)) (node (lf 11342766217) (lf 8265096193911231774748) (lf 11342766217) (lf 11342766217)) (node (lf 114912858300615) (lf 9150539929242110165056) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695761) (lf 801715503818473480) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222791) (lf 9150449830861283524624) (lf 8707773031077955321912) (lf 11745222791)) (node (lf 91882494582086001678942224) (lf 138546787024940) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 64327672045589) (lf 1008923970718318668) (lf 64327672045589) (lf 64327672045589)) (node (lf 14020088513050675216444) (lf 1062926485121531916) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 116558232961156) (lf 426008) (lf 9003074078436385194076) (lf 116558232961156)) (node (lf 136351858475176) (lf 8855274920576303972398) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057741) (lf 76972189679628) (lf 68725987057741) (lf 68725987057741)) (node (lf 3359007) (lf 7305739396888977145876) (lf 3359007) (lf 3359007))) (node (node (lf 778273) (lf 1117015860944044056) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 1008923970718318644) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 1098986069003329604) (lf 1941733) (lf 1941733)) (node (lf 3260753) (lf 8707709970787567370278) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 9002812842170206535722) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 783712100559470620) (lf 6509830169) (lf 6509830169)) (node (lf 963883583311200390) (lf 7822347328837284118582) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282196226605860044840) (lf 1044956066809110620) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5033271307) (lf 8855139796094808195088) (lf 1044950569250865200) (lf 5033271307)) (node (lf 128655344099466) (lf 9150368779262130241576) (lf 128655344099466) (lf 128655344099466)) (node (lf 132506252353743) (lf 15033172044) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727597867123) (lf 8707709954294892953608) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 88520417976457) (lf 9150666003643397701648) (lf 8117477222917199183932) (lf 88520417976457)) (node (lf 64325255864341) (lf 1116998268757737516) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 8855419053356566134862) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072825) (lf 7674728317161321299980) (lf 2072825) (lf 2072825))) (node (node (lf 6107389979) (lf 927847081589604376) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 8265123225404600696878) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520916) (lf 909808494965243924) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3227955) (lf 8560172037099036901396) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9002893906963499352106) (lf 9463472261)) (node (lf 1867908) (lf 8264979100320919928860) (lf 1867908) (lf 1867908)) (node (lf 1053955576127045770) (lf 8265105217603160948794) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742763) (lf 8707493781512778776584) (lf 7315742763) (lf 7315742763))) (node (node (lf 42334217707533) (lf 1116971880478507024) (lf 7305793456577180106802) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 116559507521576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 120410953392339) (lf 138552693194836) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863588) (lf 8707908112678497615880) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570453523) (lf 1008898681950502936) (lf 9002920942854914785348) (lf 5570453523)) (node (lf 101167352037526) (lf 136347495530540) (lf 101167352037526) (lf 101167352037526)) (node (lf 1549304248956272724) (lf 9298167937122211463254) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3293443) (lf 6789149498030877360148) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 16912449560) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472891) (lf 954865381221548084) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 114355585286192) (lf 876645) (lf 876645)) (node (lf 3506497) (lf 9003001981259928535060) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 945857082320945200) (lf 9597689991)) (node (lf 1035927981531652230) (lf 136349911810076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59929625501773) (lf 981890277923455040) (lf 59929625501773) (lf 59929625501773)) (node (lf 110016824868412175078228012) (lf 7231871349203642138632) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171471) (lf 1008885487811067920) (lf 8560136028093227171896) (lf 1171471)) (node (lf 62125695688721) (lf 1135002771930857516) (lf 62125695688721) (lf 62125695688721)) (node (lf 51132995624981) (lf 954876376337989708) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712016057) (lf 6789167508031340363788) (lf 16712016057) (lf 16712016057))) (node (node (lf 46732801155093) (lf 95661001654296) (lf 8707800062571324244042) (lf 46732801155093)) (node (lf 66524279119913) (lf 1135030259721961516) (lf 66524279119913) (lf 66524279119913)) (node (lf 120410617757850) (lf 882780300131205128) (lf 120410617757850) (lf 120410617757850)) (node (lf 3490065) (lf 936830091722620948) (lf 3490065) (lf 3490065))) (node (node (lf 103914386137229) (lf 1080980466318344216) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779502624) (lf 16643981364) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7315726437) (lf 909830485197799484) (lf 7315726437) (lf 7315726437)) (node (lf 3195211) (lf 1044926379994775590) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740061023700435124228) (lf 756683904919994384) (lf 945863679390810160) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 8855446047466539712540) (lf 128104447402121) (lf 128104447402121)) (node (lf 114363102478478) (lf 9150548936441364922432) (lf 114363102478478) (lf 114363102478478)) (node (lf 13577312605488510992432) (lf 909801896485978120) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187857) (lf 119856431841296) (lf 9002947957855609290808) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 954863182198259756) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330785941) (lf 1008926169741606988) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549853) (lf 6936804511016068513804) (lf 16980549853) (lf 16980549853))) (node (node (lf 12282159251) (lf 123151745187864) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 8855301942174068244526) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 882782499154460684) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162407) (lf 8117396136133673811988) (lf 3162407) (lf 3162407))) (node (node (lf 188431) (lf 1135043453861691416) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 1135030259721961524) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 1098987168514957382) (lf 1892455) (lf 1892455)) (node (lf 3195219) (lf 9002893904764476096550) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8707691958588081111082) (lf 1597573)) (node (lf 10805813393) (lf 8855220867485170778140) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 1099005860212703327) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10403029131) (lf 7084306408210998558736) (lf 1062970465587003440) (lf 10403029131)) (node (lf 59926672416811) (lf 1008898681950601256) (lf 59926672416811) (lf 59926672416811)) (node (lf 131956429430990) (lf 116562057658446) (lf 131956429430990) (lf 131956429430990)) (node (lf 68727329169461) (lf 8117450172732132589576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 720655664502898824) (lf 85765396856856) (lf 8560226102284798001212) (lf 720655664502898824)) (node (lf 11363716799950764785684) (lf 14227767340) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14430027926) (lf 9150666037728258162766) (lf 14430027926) (lf 14430027926)) (node (lf 2040049) (lf 9002893890470824935436) (lf 2040049) (lf 2040049))) (node (node (lf 14698127515) (lf 1008911876090232856) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 9150666020136072118318) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 1044916484390510612) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3359031) (lf 8560199058696801173524) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 846774590507466800) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 7822284264148849655836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 9298276008120105762874) (lf 51132727140427) (lf 51132727140427)) (node (lf 15772246187) (lf 6936642379230459625480) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000834017446539126980612) (lf 6862972500923845558288) (lf 8117450195821876772914) (lf 81000834017446539126980612)) (node (lf 11745443982) (lf 1080956277062467624) (lf 11745443982) (lf 11745443982)) (node (lf 133605361377491) (lf 136353804124246) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982748884) (lf 6789068428839538032652) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161191059) (lf 3490021400) (lf 8117513256112264724548) (lf 14161191059)) (node (lf 31339772813337) (lf 981901273039798316) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549304248956272664) (lf 8855446081551400173658) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3178761) (lf 7748380189865518874644) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 119852807847960) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 927847081589604404) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942187) (lf 129749620351024) (lf 942187) (lf 942187)) (node (lf 3195205) (lf 765703199339659302) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 1098979471933243440) (lf 11208351879)) (node (lf 57727649128487) (lf 1008892084881031196) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458639373) (lf 1135012667535753280) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957302051044) (lf 8560036922513145774088) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301739535) (lf 8855256889685120040976) (lf 7674728341350577111096) (lf 5301739535)) (node (lf 35737416605713) (lf 426028) (lf 35737416605713) (lf 35737416605713)) (node (lf 6241820741) (lf 1135020364117164108) (lf 6241820741) (lf 6241820741)) (node (lf 8255135803) (lf 8707628891700623392780) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840614172431630340) (lf 954858784151683096) (lf 8707854105766852788298) (lf 83418980840614172431630340)) (node (lf 66524816023577) (lf 864786790262145070) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 945830694914506760) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326229) (lf 1062930883168043028) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 1008923970718318616) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 119852807847988) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 891820484734795844) (lf 7315693637) (lf 7315693637)) (node (lf 3342667) (lf 8560090982201348735014) (lf 3342667) (lf 3342667)))) (node (node (node (lf 92918464454791) (lf 819734300642705424) (lf 1098986069003108400) (lf 92918464454791)) (node (lf 128105521160329) (lf 92362466754600) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412365) (lf 9150566950839874437184) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856721) (lf 1062924286098276360) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 26939175837705) (lf 138548129792016) (lf 9003002001051137835064) (lf 26939175837705)) (node (lf 102266796662930) (lf 12482723884) (lf 102266796662930) (lf 102266796662930)) (node (lf 134705007206597) (lf 1117024657037197388) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980353213) (lf 8117396131735627300876) (lf 16980353213) (lf 16980353213))) (node (node (lf 14429905047) (lf 864791188308672536) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 116559910174766) (lf 102816351084699) (lf 102816351084699)) (node (lf 105180088500219139439820828) (lf 945832893937762316) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3326247) (lf 7231970434992514236436) (lf 3326247) (lf 3326247))) (node (node (lf 1319063) (lf 6862945485923151052828) (lf 1319063) (lf 1319063)) (node (lf 125357547602052) (lf 7822284278442500816950) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274535) (lf 1044946171204460618) (lf 7047274535) (lf 7047274535)) (node (lf 3178841) (lf 8707908129171172032550) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 936842186350526506) (lf 90117)) (node (lf 87971266216078) (lf 864776894657429532) (lf 87971266216078) (lf 87971266216078)) (node (lf 12027664488512300269574) (lf 12214435894) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 1044949469739343952) (lf 15503777959) (lf 15503777959))) (node (node (lf 92368171745412) (lf 1008885487810838544) (lf 1062960569982206000) (lf 92368171745412)) (node (lf 90068884532266470469812234) (lf 1080956277062205480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192781) (lf 9150666030031676768320) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679251) (lf 7674674271766769500168) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907429028706310520840) (lf 7896161305839299887120) (lf 7674728343549600366652) (lf 82209907429028706310520840)) (node (lf 31339638579221) (lf 1135009369000722476) (lf 31339638579221) (lf 31339638579221)) (node (lf 990909030104334484) (lf 8265096221399022469198) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1139544861982818492) (lf 7305757406889440149516) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 31337759285257) (lf 1080963973643681816) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816283967642) (lf 1080959575597350958) (lf 102816283967642) (lf 102816283967642)) (node (lf 139103053766869) (lf 747678908379611156) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326251) (lf 8117414150532183326740) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3260771) (lf 8117414162626811232298) (lf 1089541)) (node (lf 319523) (lf 954848888547082268) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 8855301948771138011194) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117020816129425576) (lf 630578717843881992) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476885643) (lf 819734300642869264) (lf 6936804531906789441586) (lf 11476885643)) (node (lf 59927477755949) (lf 9150404808059149271080) (lf 59927477755949) (lf 59927477755949)) (node (lf 131956429430928) (lf 136353267253326) (lf 131956429430928) (lf 131956429430928)) (node (lf 112434676557187076642734132) (lf 8560199052099731406856) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 936836693155217544) (lf 1008892084880637976) (lf 8707908141265799938108) (lf 936836693155217544)) (node (lf 93696104730989123407757334) (lf 16643981356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967255) (lf 9298167936022699835476) (lf 8120967255) (lf 8120967255)) (node (lf 1843393) (lf 9002920912068589207564) (lf 1843393) (lf 1843393))) (node (node (lf 14698373275) (lf 13825064984) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311917) (lf 954863182198259764) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843297) (lf 1098969576328912934) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 9002947938064399990804) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3457393) (lf 1062947375842476080) (lf 1613957)) (node (lf 100616656707719) (lf 10469605404) (lf 100616656707719) (lf 100616656707719)) (node (lf 42336231399437) (lf 123158187999296) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 8707529810309797806088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720901) (lf 9150368766067990708240) (lf 9002947954557074407474) (lf 86321394720901)) (node (lf 26941189365777) (lf 864786790262095916) (lf 26941189365777) (lf 26941189365777)) (node (lf 8929206034056095482002) (lf 138553095848026) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 9002677717688710758412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 5100634136) (lf 8707854102468317904964) (lf 14161436819)) (node (lf 31339772715033) (lf 1008923970718318636) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 9298276029010826690656) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 6936741465019331723284) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 954876376337989656) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 1135012667535654964) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 882806688410271800) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 828753594659766310) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 945859281344233520) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 8043708243428550230044) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523139655) (lf 7896161332227578953792) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 6936741458422261956616) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 7822284257551779889168) (lf 9002893914660080746552) (lf 13892722831)) (node (lf 62125695639569) (lf 119852807651372) (lf 62125695639569) (lf 62125695639569)) (node (lf 7852433429) (lf 1117009263874179148) (lf 7852433429) (lf 7852433429)) (node (lf 68727329235005) (lf 936825693676109836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85771907383428) (lf 1135002771930857496) (lf 9003002015344788996178) (lf 85771907383428)) (node (lf 136902151184553) (lf 1080959575597154350) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555767885) (lf 666609717040283660) (lf 53332555767885) (lf 53332555767885)) (node (lf 3473693) (lf 9002812830075578630164) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615890572) (lf 1117012562409111576) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 1008922871206674484) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 1044942872669356095) (lf 1908965) (lf 1908965)) (node (lf 3178833) (lf 7674692302657953431590) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 90119) (lf 3277149) (lf 1098971775351783466) (lf 90119)) (node (lf 6509830173) (lf 1008892084880769052) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 136351656640566) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820840) (lf 1044950569250971730) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1006739467) (lf 85771570872336) (lf 1062963868517138480) (lf 1006739467)) (node (lf 102266259726474) (lf 95668786282536) (lf 102266259726474) (lf 102266259726474)) (node (lf 12396716473473078771788) (lf 14227767372) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16443662515) (lf 7674692286165279014920) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 9150548910053085855760) (lf 9002893916859104002108) (lf 79724190736521)) (node (lf 64324987412501) (lf 954868679756480556) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653250196) (lf 8855401038958056620110) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 974943) (lf 8707709956493916209164) (lf 974943) (lf 974943))) (node (node (lf 84626873552489231146975240) (lf 1135009369000722456) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026781) (lf 9150512897748741242926) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 846758100181942292) (lf 123709890928797) (lf 123709890928797)) (node (lf 3244337) (lf 7453367392674450538516) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 7453367404769078444074) (lf 1409392645)) (node (lf 1376388) (lf 7084387479601361141788) (lf 1376388) (lf 1376388)) (node (lf 129206509461643) (lf 131953878499386) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449976939) (lf 7453115184498247565320) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 954842291477250064) (lf 9002839868166017318962) (lf 1155085)) (node (lf 1433647) (lf 9150449844055423057960) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 123159530176596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028053) (lf 9002956938666584981512) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422724115) (lf 819747494782369816) (lf 8117477227315245695044) (lf 3422724115)) (node (lf 100617327796375) (lf 117653516156972) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256153) (lf 9150566962934502342742) (lf 6510256153) (lf 6510256153)) (node (lf 3219847) (lf 8707908114877520871436) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 15033171992) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810909) (lf 1135007169977434164) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890896033) (lf 1098971775352168490) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408193) (lf 9002956945263654748180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 891813885987192880) (lf 2617319431)) (node (lf 1035927981531660455) (lf 119857237147676) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 51132727140421) (lf 927847081589702720) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016824881924623630630956) (lf 6567788562548890320904) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 85771571798154) (lf 9664102416) (lf 9003074055346641010738) (lf 85771571798154)) (node (lf 62125695688745) (lf 1008901980485435436) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933397) (lf 136355548954736) (lf 5704933397) (lf 5704933397)) (node (lf 16712114409) (lf 8560036924712169029644) (lf 16712114409) (lf 16712114409))) (node (node (lf 29139004465171) (lf 131948911886360) (lf 9003074065242245660740) (lf 29139004465171)) (node (lf 35737953542169) (lf 1135026961187029036) (lf 35737953542169) (lf 35737953542169)) (node (lf 990912328639266970) (lf 747672311309844488) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408145) (lf 846758097833033748) (lf 3408145) (lf 3408145))) (node (node (lf 103914654638229) (lf 1080977167783411736) (lf 103914654638229) (lf 103914654638229)) (node (lf 96716463925156082222497824) (lf 14630469684) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990851) (lf 1062950674377728056) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 936839987327270950) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541666230281) (lf 15033172003) (lf 1098981670956531760) (lf 22541666230281)) (node (lf 15637749927) (lf 8855392004271011168284) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300559) (lf 9298113881832055013440) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695729) (lf 828737101985349640) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892706439) (lf 9664299024) (lf 8117504242315940200504) (lf 13892706439)) (node (lf 1466419) (lf 864791188308672556) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1080981565829988428) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020088513050138345532) (lf 1098955282677366796) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 954848892909928580) (lf 5100699672) (lf 9003074085033454960744) (lf 954848892909928580)) (node (lf 136352328261800) (lf 105564793733166) (lf 136352328261800) (lf 136352328261800)) (node (lf 53332555702301) (lf 801717705861644300) (lf 53332555702301) (lf 53332555702301)) (node (lf 3440927) (lf 7453313349478921994260) (lf 3440927) (lf 3440927))) (node (node (lf 221207) (lf 1135030259721961496) (lf 221207) (lf 221207)) (node (lf 11953940565911115702338) (lf 1135024762163740724) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443547845) (lf 909835982755938374) (lf 16443547845) (lf 16443547845)) (node (lf 3293521) (lf 7748515307749944885286) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 6936804527508742930474) (lf 1106053)) (node (lf 4362346513) (lf 6862972507520915324956) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177349128326) (lf 8855392018564662329398) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860028456) (lf 1062970465587028060) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 2885902347) (lf 756683905188560912) (lf 1062964968028782640) (lf 2885902347)) (node (lf 1053944579064422538) (lf 9297942731852075089960) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 123709085573265) (lf 16107044940) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867093) (lf 7453367386077380771848) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114908697043081) (lf 9298239956233342550032) (lf 8560199080687033729084) (lf 114908697043081)) (node (lf 64325524299797) (lf 1135012667535654956) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430126278) (lf 9150566958536455831630) (lf 14430126278) (lf 14430126278)) (node (lf 2072817) (lf 8117450174931155845132) (lf 2072817) (lf 2072817))) (node (node (lf 10537361555) (lf 954868679756480536) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 8855446057362144362542) (lf 68723570860085) (lf 68723570860085)) (node (lf 1008927827197329564) (lf 936830092729516052) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375413) (lf 8707745989688981749780) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 8707908131370195288106) (lf 10000343173)) (node (lf 1368103) (lf 8855274910680699322396) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 9298122885732774887482) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 6124985639985762959368) (lf 7181262891) (lf 7181262891))) (node (node (lf 42334217805837) (lf 1134986279256424464) (lf 7453367409167124955186) (lf 42334217805837)) (node (lf 96218744414351) (lf 123156577386536) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 119861129461846) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982863572) (lf 9003056017858387312648) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10134659219) (lf 1116985074618007576) (lf 8117504248913009967172) (lf 10134659219)) (node (lf 100617260679318) (lf 138546787221548) (lf 100617260679318) (lf 100617260679318)) (node (lf 1549291054145634328) (lf 9150666042126304673878) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3318163) (lf 6936723450620822208532) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 113254932774936) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 1080966172666970164) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 115455096930352) (lf 942181) (lf 942181)) (node (lf 3522881) (lf 8707908119275567382548) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 990893079265738800) (lf 10134560903)) (node (lf 1384489) (lf 138548935098396) (lf 1384489) (lf 1384489)) (node (lf 51132727140365) (lf 1008911876090331200) (lf 51132727140365) (lf 51132727140365)) (node (lf 110016824881924623227781164) (lf 7453232278088559411208) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1140973579) (lf 1080943082922737680) (lf 8707709980683172020280) (lf 1140973579)) (node (lf 35737416605737) (lf 100059182432300) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135158341) (lf 963883575726948428) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905574121656) (lf 6936741460621285212172) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 46732801187861) (lf 864786790262095896) (lf 9002947967751213940810) (lf 46732801187861)) (node (lf 66524279119897) (lf 1117024657037197356) (lf 66524279119897) (lf 66524279119897)) (node (lf 1810525) (lf 891787499385962504) (lf 1810525) (lf 1810525)) (node (lf 3522833) (lf 945837291111579668) (lf 3522833) (lf 3522833))) (node (node (lf 121506572181645) (lf 1117009263874179096) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806208975238511067168) (lf 16912449588) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852597349) (lf 936852082962071612) (lf 7852597349) (lf 7852597349)) (node (lf 3244363) (lf 1062940778772693030) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061028098481635332) (lf 79167790186512) (lf 990899676335603760) (lf 9740061028098481635332)) (node (lf 12416524425) (lf 9150593952646429409308) (lf 12416524425) (lf 12416524425)) (node (lf 114363102445710) (lf 9298122889031309770816) (lf 114363102445710) (lf 114363102445710)) (node (lf 13577312605488510795824) (lf 936823494652854280) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9346855575561) (lf 123154966773776) (lf 9002956965054864048184) (lf 9346855575561)) (node (lf 92487031319406406267060242) (lf 1080963973643681836) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 134704470319301) (lf 1080987063388209228) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549821) (lf 7231952416195958210572) (lf 16980549821) (lf 16980549821))) (node (node (lf 14429642899) (lf 131948911951896) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 9150449847353957941294) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 891789698409218060) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211559) (lf 8560117993903508357140) (lf 3211559) (lf 3211559))) (node (node (lf 778255) (lf 756690502258327580) (lf 778255) (lf 778255)) (node (lf 97926681115943859833552900) (lf 1135039055815114804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 936859779543466058) (lf 7449944167) (lf 7449944167)) (node (lf 3227987) (lf 8560199068592405823526) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 9002839863767970807850) (lf 1138823)) (node (lf 12953329821) (lf 9150368772665060474908) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 105565599039546) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803241) (lf 1099008059235991647) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476770955) (lf 92368640737296) (lf 1098999263142838320) (lf 11476770955)) (node (lf 33538124898317) (lf 1080956277062271016) (lf 33538124898317) (lf 33538124898317)) (node (lf 123159329751184) (lf 117661569302606) (lf 123159329751184) (lf 123159329751184)) (node (lf 112434676557187077582389332) (lf 8560172030501967134728) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7674566190327676371080) (lf 864776894657298456) (lf 8707800054874742849596) (lf 7674566190327676371080)) (node (lf 11363716799950966136852) (lf 14362001452) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 118211594469526) (lf 8265105231896812109908) (lf 118211594469526) (lf 118211594469526)) (node (lf 2040033) (lf 7674755338759085572108) (lf 2040033) (lf 2040033))) (node (node (lf 12550627475) (lf 1080969471201902616) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 9298239972726016966702) (lf 35738221977645) (lf 35738221977645)) (node (lf 794719) (lf 1062930883168428052) (lf 794719) (lf 794719)) (node (lf 3424567) (lf 8707773011286746021908) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155205) (lf 3285391) (lf 882803388063301680) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 8265006121918684200988) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162635) (lf 12885524544) (lf 59928820162635) (lf 59928820162635)) (node (lf 129758144315562) (lf 7231790284410349322248) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 81000834017453136398098442) (lf 7084333429808762830864) (lf 8560172053591711318066) (lf 81000834017453136398098442)) (node (lf 11745411214) (lf 8855446054063609479208) (lf 11745411214) (lf 11745411214)) (node (lf 120410953375891) (lf 138552827412566) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 6936642381429482881036) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 100059182366744) (lf 8560235113882099269700) (lf 12013723795)) (node (lf 66524279136309) (lf 1008922871206674476) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248956256280) (lf 9298239996915272777818) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 3211529) (lf 8560036929110215540756) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 123151745384472) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551150198940) (lf 954868679756480564) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 134148203995184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 6936741474914936373286) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 882808885621522480) (lf 13355835527)) (node (lf 31338833174537) (lf 1116978477548535836) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 7896134310629814681664) (lf 59928551661581) (lf 59928551661581)) (node (lf 138554573168874) (lf 8707610875103090622472) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301985295) (lf 9150404794865009737744) (lf 7748515317645549535288) (lf 5301985295)) (node (lf 62126769446957) (lf 5100699692) (lf 62126769446957) (lf 62126769446957)) (node (lf 7852499029) (lf 963886874261880908) (lf 7852499029) (lf 7852499029)) (node (lf 2072701) (lf 828739301008605196) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371454885892) (lf 963865983540641816) (lf 8707908148962381332554) (lf 83418980840616371454885892)) (node (lf 66524279021593) (lf 11677368366) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555816989) (lf 990866691188293640) (lf 53332555816989) (lf 53332555816989)) (node (lf 3424537) (lf 1098959680723877908) (lf 3424537) (lf 3424537))) (node (node (lf 8117288054694580748428) (lf 1080981565829988376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 123151745384500) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 909834883244310596) (lf 7852564549) (lf 7852564549)) (node (lf 3457357) (lf 9002812839971183280166) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92918464454789) (lf 864770297587499024) (lf 936857579513495600) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 837761893560320040) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843434573) (lf 9298140903429819285568) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177937) (lf 1098953083654111240) (lf 16175177937) (lf 16175177937))) (node (node (lf 44531361882121) (lf 954842291477512208) (lf 8707908139066776682552) (lf 44531361882121)) (node (lf 133053390700723) (lf 102259682132012) (lf 133053390700723) (lf 133053390700723)) (node (lf 121510330671253) (lf 1135039055815114828) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664527069) (lf 8560117989505461846028) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 963870385950048390) (lf 12214255640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 846779546229620890) (lf 123156980039726) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 105181121531399715726983196) (lf 990868890211549196) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3162411) (lf 7305757411287486660628) (lf 3162411) (lf 3162411))) (node (node (lf 1319055) (lf 92369446043676) (lf 1319055) (lf 1319055)) (node (lf 1026937276495052932) (lf 8265006136212335362102) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 1062960569982378058) (lf 7986798631) (lf 7986798631)) (node (lf 3211609) (lf 9003056034351061729318) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 990885382684278826) (lf 155653)) (node (lf 2214830105) (lf 10469343260) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 116560447045686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127558852591782) (lf 1062963868517261392) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 92368641532038) (lf 1080943082922508304) (lf 945870276460675120) (lf 92368641532038)) (node (lf 90068884532267569981440010) (lf 1116985074618040360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395921) (lf 9298239982621621616704) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679219) (lf 8560117987306438590472) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429036952849072140) (lf 8855391997673941401616) (lf 8117450201319434911804) (lf 82209907429036952849072140)) (node (lf 64325255864371) (lf 12885426220) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364884) (lf 8855392031758801862734) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007735) (lf 7453331359479384997900) (lf 1007735) (lf 1007735))) (node (node (lf 1677893641) (lf 1116992771199516696) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 1116988373153185838) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 801722103908155412) (lf 121510733455517) (lf 121510733455517)) (node (lf 3457325) (lf 8560136008302017871892) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3309923) (lf 8560136020396645777450) (lf 872488965)) (node (lf 352291) (lf 1008892084880834588) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 9150449853951027707962) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465768) (lf 6789032397843495747592) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624369291) (lf 864770297587662864) (lf 7231952437086679138354) (lf 13624369291)) (node (lf 59926672416781) (lf 105564391079976) (lf 59926672416781) (lf 59926672416781)) (node (lf 63227757764691) (lf 138552290541646) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104933028083) (lf 8707773004689676255240) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 1080949679992307736) (lf 9003074060844199149628) (lf 1204243)) (node (lf 101717107957927) (lf 16912449580) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510272537) (lf 9150666041026793046100) (lf 6510272537) (lf 6510272537)) (node (lf 3162371) (lf 8117504218126684389388) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 14227767320) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 1008906378532012084) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321745) (lf 882798991828877354) (lf 6510321745) (lf 6510321745)) (node (lf 3506491) (lf 8117513229723985657876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1098976173398310960) (lf 1105927)) (node (lf 127005875314855) (lf 113260167282716) (lf 127005875314855) (lf 127005875314855)) (node (lf 59929625469003) (lf 131954281152576) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 9002677715489687502856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 702640716170477700) (lf 9297942718657935556624) (lf 8707854092572713254962) (lf 702640716170477700)) (node (lf 62125695688749) (lf 11677319212) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 131956428636256) (lf 1744981) (lf 1744981)) (node (lf 8121131065) (lf 6272640659568023879692) (lf 8121131065) (lf 8121131065))) (node (node (lf 7748434236364146507923) (lf 116553870049304) (lf 9003002007648207601732) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 1117010363385823276) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 9298276037806919712880) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 7231889370199221420052) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 963883575726948376) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 622644) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 909828286174543928) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 846767993437683750) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 3539325) (lf 990895278289027120) (lf 1122313)) (node (lf 57728185999369) (lf 9298086840443081441308) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929465358) (lf 8265096213702441074752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 8560054936911655288840) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 8265006115321614434320) (lf 8117477220718175928376) (lf 11745222795)) (node (lf 62126769446929) (lf 123151745187884) (lf 62126769446929) (lf 62126769446929)) (node (lf 64327672045637) (lf 1135023662652096588) (lf 64327672045637) (lf 64327672045637)) (node (lf 68726792364093) (lf 990868890009862156) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 954848892909928580) (lf 100059182432280) (lf 9003056058540317540434) (lf 954848892909928580)) (node (lf 105565532897448) (lf 1135002771930906670) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725987057749) (lf 747674510333100044) (lf 68725987057749) (lf 68725987057749)) (node (lf 3490077) (lf 6936804515414115024916) (lf 3490077) (lf 3490077))) (node (node (lf 270363) (lf 1135026961187029016) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 1080980466318344244) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1044942872669577284) (lf 16443613413) (lf 16443613413)) (node (lf 3211601) (lf 8117414160427787976742) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155655) (lf 3293533) (lf 7231925411090868355114) (lf 155655)) (node (lf 2214797329) (lf 1080949679992438812) (lf 2214797329) (lf 2214797329)) (node (lf 118211393151111) (lf 1116992771199696950) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040680) (lf 1062964968028889170) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1812045835) (lf 7822122127965194256400) (lf 1098992666072973360) (lf 1812045835)) (node (lf 128655344124075) (lf 8264925063722461151272) (lf 128655344124075) (lf 128655344124075)) (node (lf 12396644407632502292496) (lf 14362001484) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16309182643) (lf 8117414143935113560072) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059469) (lf 9298122862643030704144) (lf 8707755018878469062716) (lf 114908697059469)) (node (lf 33538930286613) (lf 1008911876090232876) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 9150548944137946316878) (lf 1761367) (lf 1761367)) (node (lf 909407) (lf 9002857861673805905932) (lf 909407) (lf 909407))) (node (node (lf 3959660571) (lf 12885426200) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 8265105211006091182126) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 882786897200971796) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162419) (lf 7748515297854340235284) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 8560172049193664806954) (lf 4630618117)) (node (lf 1867944) (lf 102265050841116) (lf 1867944) (lf 1867944)) (node (lf 1053962173398212802) (lf 138550948364346) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255283307) (lf 8117197971152999383048) (lf 8255283307) (lf 8255283307))) (node (node (lf 24740957921293) (lf 1008885487811002384) (lf 7674692309255023198258) (lf 24740957921293)) (node (lf 26941189349415) (lf 9298023796645367906344) (lf 26941189349415) (lf 26941189349415)) (node (lf 102158438020455122562727954) (lf 131955623329876) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641205973) (lf 8560280116893024223240) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570207763) (lf 864783491727163416) (lf 8560199085085080240196) (lf 5570207763)) (node (lf 828762948696850582) (lf 123151745384492) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8120868889) (lf 8855446079352376918102) (lf 8120868889) (lf 8120868889)) (node (lf 3260675) (lf 9003074034455920082956) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 16107044888) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 12482723892) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709823778976) (lf 107758515421232) (lf 123709823778976) (lf 123709823778976)) (node (lf 3440961) (lf 8560280123490093989908) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 909828284765110320) (lf 4764803079)) (node (lf 1035923583082487942) (lf 123155772080156) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 59928820162629) (lf 954868679756578880) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 6789149491433807593480) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 85771370446980) (lf 79169937899536) (lf 7674692312553558081592) (lf 85771370446980)) (node (lf 35737416622097) (lf 1080959575597105196) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132995625029) (lf 138554572243056) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114361) (lf 8707610877302113878028) (lf 16712114361) (lf 16712114361))) (node (node (lf 29139004497941) (lf 136347495268376) (lf 8117504252211544850506) (lf 29139004497941)) (node (lf 66524816023605) (lf 1080987063388209196) (lf 66524816023605) (lf 66524816023605)) (node (lf 120960977617050) (lf 74773166424072) (lf 120960977617050) (lf 120960977617050)) (node (lf 3440913) (lf 882786895388868628) (lf 3440913) (lf 3440913))) (node (node (lf 103914654638221) (lf 981901273039798296) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806208975238779568176) (lf 15033172020) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1089999768121016514) (lf 1098979471933562936) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3342663) (lf 945847186716229670) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79790579942186610048679940) (lf 15033172035) (lf 909834881834975280) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 9298113862040845713436) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813078204559) (lf 8265105220901695832128) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 846751500763267080) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892968591) (lf 113259361976336) (lf 8560226100085774745656) (lf 13892968591)) (node (lf 32439284441139) (lf 12214255660) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785989) (lf 1117010363385823308) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020088509751603462204) (lf 6789203536828359393292) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 116558702747780) (lf 116553870114840) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 864786791067549742) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 828739303625916428) (lf 68725987057693) (lf 68725987057693)) (node (lf 3473695) (lf 7674674278363839266836) (lf 3473695) (lf 3473695))) (node (node (lf 221199) (lf 1117024657037197336) (lf 221199) (lf 221199)) (node (lf 11953868503918561476612) (lf 1135026961187029044) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2007269) (lf 990900776048754758) (lf 2007269) (lf 2007269)) (node (lf 3342673) (lf 8560172046994641551398) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 7231952432688632627242) (lf 1138821)) (node (lf 6509830161) (lf 783712102170083356) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575395639430) (lf 9150539923744552026166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 1098999263142862940) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033517067) (lf 6420223621556246741008) (lf 1098993765584617520) (lf 5033517067)) (node (lf 33538393350187) (lf 837761893560385576) (lf 33538393350187) (lf 33538393350187)) (node (lf 132505178595473) (lf 16643981388) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867061) (lf 7674728314962298044424) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114909770817677) (lf 85764859985944) (lf 8707773033276978577468) (lf 114909770817677)) (node (lf 11363716799950966136882) (lf 622636) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118211594469526) (lf 9298140911126400680014) (lf 118211594469526) (lf 118211594469526)) (node (lf 2072801) (lf 8560172032700990390284) (lf 2072801) (lf 2072801))) (node (node (lf 10537361547) (lf 963875879145439256) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 9150593962542034059310) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520860) (lf 945837291984273428) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3391797) (lf 9002893894868871446548) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122437) (lf 3244397) (lf 9003074050948594499626) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 105563585773596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 8265123232001670463546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 666607514862911496) (lf 15906726091) (lf 15906726091))) (node (node (lf 80999653353768227677749252) (lf 783705503489703952) (lf 7674728338052042227762) (lf 80999653353768227677749252)) (node (lf 96218677297294) (lf 131952670539816) (lf 96218677297294) (lf 96218677297294)) (node (lf 118211795902611) (lf 123159664394326) (lf 118211795902611) (lf 118211795902611)) (node (lf 1117027414004498644) (lf 6272559594774731063308) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10403094675) (lf 1134999473395925016) (lf 8560226106682844512324) (lf 10403094675)) (node (lf 1515577) (lf 1008919572671741996) (lf 1515577) (lf 1515577)) (node (lf 12691900407449786155032) (lf 9298239994716249522262) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3326211) (lf 7231871355800711905300) (lf 3326211) (lf 3326211))) (node (node (lf 85835946946058649289785356) (lf 116553870311448) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 105565801365660) (lf 12885426228) (lf 105565801365660) (lf 105565801365660)) (node (lf 876647) (lf 127550328660016) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 9003056024455457079316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 1044936275599491120) (lf 11208302727)) (node (lf 31339370061863) (lf 954848888547278876) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162573) (lf 1080969471202000960) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135039063399416036) (lf 7748380183268449107976) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973575) (lf 7084369458605781860368) (lf 9002857885863061717048) (lf 1140973575)) (node (lf 26941055115281) (lf 102258474123308) (lf 26941055115281) (lf 26941055115281)) (node (lf 46734814781461) (lf 981897974504865868) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 7231889365801174908940) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980732527781374738436) (lf 11677319192) (lf 8560235117180634153034) (lf 83418980732527781374738436)) (node (lf 35737953443865) (lf 1135039055815114796) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817045) (lf 909801897895477256) (lf 53332555817045) (lf 53332555817045)) (node (lf 3277077) (lf 990873288056373268) (lf 3277077) (lf 3277077))) (node (node (lf 121508719730837) (lf 1135023662652096536) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559225) (lf 116553870311476) (lf 12953559225) (lf 12953559225)) (node (lf 7047258181) (lf 990895278490615868) (lf 7047258181) (lf 7047258181)) (node (lf 3260747) (lf 1098969576328527910) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740061028098951421958) (lf 783705503086870544) (lf 1044942872669356080) (lf 9740061028098951421958)) (node (lf 15637881001) (lf 9150666010240467468316) (lf 15637881001) (lf 15637881001)) (node (lf 113813011087502) (lf 8265123235300205346880) (lf 113813011087502) (lf 113813011087502)) (node (lf 13577312605488242360368) (lf 945830694041813000) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 26939175854089) (lf 131951059927056) (lf 8560280143281303289912) (lf 26939175854089)) (node (lf 102816619585683) (lf 1116992771199516716) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 1117015860944044108) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980484317) (lf 7453313345080875483148) (lf 16980484317) (lf 16980484317))) (node (node (lf 12282159239) (lf 136347495333912) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 9298023799943902789678) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718491165) (lf 909804096918732812) (lf 68725718491165) (lf 68725718491165)) (node (lf 3227943) (lf 8707691946493453205524) (lf 3227943) (lf 3227943))) (node (node (lf 86441664369572614215221262) (lf 6420223628153316507676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125358554259650) (lf 105565330604086) (lf 125358554259650) (lf 125358554259650)) (node (lf 7986815079) (lf 945866978798223434) (lf 7986815079) (lf 7986815079)) (node (lf 3277139) (lf 9002956955159259398182) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 7231970447087142141994) (lf 1204359)) (node (lf 15100813469) (lf 864776894657495068) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385855918146) (lf 864793388137316410) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1117024664621465828) (lf 5460866824533992112136) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624254603) (lf 8855193839290336739344) (lf 1062977062656868400) (lf 13624254603)) (node (lf 59927477723179) (lf 1134999473396023336) (lf 59927477723179) (lf 59927477723179)) (node (lf 131955422773392) (lf 119860592590926) (lf 131955422773392) (lf 131955422773392)) (node (lf 112434676557187077582258228) (lf 8707745983091911983112) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 936828446616682632) (lf 10469212184) (lf 9002947960054632546364) (lf 936828446616682632)) (node (lf 1499191) (lf 14630469676) (lf 1499191) (lf 1499191)) (node (lf 6510272597) (lf 9150548947436481200212) (lf 6510272597) (lf 6510272597)) (node (lf 2040001) (lf 8117477196528920117260) (lf 2040001) (lf 2040001))) (node (node (lf 14698111123) (lf 1116998268757737496) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977629) (lf 9298276001523035996206) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 1098959680724262932) (lf 778331) (lf 778331)) (node (lf 3506487) (lf 9002920916466635718676) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 936846584397054000) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 8855301932278463594524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 113262583201856) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 7674512142180183867400) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017453136196747268) (lf 95667175669776) (lf 8707746006181656166450) (lf 81000834017453136196747268)) (node (lf 96218677297294) (lf 9150666016837537234984) (lf 96218677297294) (lf 96218677297294)) (node (lf 8929206034056162730178) (lf 123159932829786) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 102258474057752) (lf 8707809066472044118084) (lf 14161207443)) (node (lf 35737953558569) (lf 1080980466318344236) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 9298276025712291807322) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 9002758786880050085908) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 131948912148504) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551351550108) (lf 1008911876090232884) (lf 138551351550108) (lf 138551351550108)) (node (lf 1892581) (lf 936846585403932722) (lf 1892581) (lf 1892581)) (node (lf 3260741) (lf 8560054953404329705510) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 891816085010481200) (lf 11208417415)) (node (lf 57728185999399) (lf 1134992876326453276) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625468941) (lf 8043708263219759530048) (lf 59929625468941) (lf 59929625468941)) (node (lf 138554371817700) (lf 9002758780282980319240) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9731956875) (lf 102264245534736) (lf 8117450199120411656248) (lf 9731956875)) (node (lf 62125695672337) (lf 113254932578348) (lf 62125695672337) (lf 62125695672337)) (node (lf 6241820693) (lf 981901273039798348) (lf 6241820693) (lf 6241820693)) (node (lf 68727732084829) (lf 846753699786522636) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 83418980840616371656237060) (lf 1008901980485435416) (lf 9003056054142271029322) (lf 83418980840616371656237060)) (node (lf 94300641436780481776877592) (lf 95662612316206) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 68725718605901) (lf 1044909887320743944) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375389) (lf 6936777493816350752788) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939732) (lf 1117010363385823256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 131948912148532) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 936856481008582724) (lf 15906709733) (lf 15906709733)) (node (lf 3408207) (lf 8560118003799113007142) (lf 3408207) (lf 3408207)))) (node (node (node (lf 756683911430455428) (lf 9663873040) (lf 1062958370958917680) (lf 756683911430455428)) (node (lf 1400875) (lf 864783491727196200) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 8855446067257749012544) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175145169) (lf 7231925392399170682888) (lf 16175145169) (lf 16175145169))) (node (node (lf 44533509398541) (lf 7822347307946563190800) (lf 9003056044246666379320) (lf 44533509398541)) (node (lf 133053122240658) (lf 954865381221548076) (lf 133053122240658) (lf 133053122240658)) (node (lf 134705007206549) (lf 1135043453861691468) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664527037) (lf 8707691942095406694412) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13745439023113) (lf 100060658843672) (lf 13745439023113) (lf 13745439023113)) (node (lf 103366643826858) (lf 131953073193006) (lf 103366643826858) (lf 103366643826858)) (node (lf 123709890978005) (lf 1044912086343999500) (lf 123709890978005) (lf 123709890978005)) (node (lf 3195179) (lf 7453331363877431509012) (lf 3195179) (lf 3195179))) (node (node (lf 1269911) (lf 8855193845887406506012) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 8855301946572114755638) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 1098989367538212938) (lf 6912794663) (lf 6912794663)) (node (lf 3227993) (lf 828755793683021866) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286725) (lf 3178845) (lf 1044928579018031146) (lf 286725)) (node (lf 2214830097) (lf 85767007600668) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 123157516910646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1098992666073096272) (lf 1908841) (lf 1908841))) (node (node (lf 92368641532036) (lf 1116971880478343184) (lf 990906273405468720) (lf 92368641532036)) (node (lf 102816082649227) (lf 783718697629237288) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843418129) (lf 9298276011418640646208) (lf 62127843418129) (lf 62127843418129)) (node (lf 7718199347) (lf 8707691939896383438856) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429036952849072136) (lf 8265105194513416765456) (lf 8560172059089269456956) (lf 82209907429036952849072136)) (node (lf 33538661834773) (lf 105558217064492) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098995421161226388) (lf 9298113889528636407886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007727) (lf 7674692288364302270476) (lf 1007727) (lf 1007727))) (node (node (lf 3825410069) (lf 1135007169977434136) (lf 3825410069) (lf 3825410069)) (node (lf 35738222026805) (lf 1135002771931103278) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 828743701672427540) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359023) (lf 8707709960891962720276) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 8707709972986590625834) (lf 1409359877)) (node (lf 417827) (lf 1080949679992504348) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 12482871354) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621449384) (lf 6936606350433440595976) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624500363) (lf 9664036880) (lf 7674674294856513683506) (lf 13624500363)) (node (lf 59927477723149) (lf 8265006128515753967656) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 117661971955796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905641320661) (lf 8560226073697495678984) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1543675923) (lf 1116978477548142616) (lf 8707755023276515573828) (lf 1543675923)) (node (lf 101717107957911) (lf 113254932774956) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120885273) (lf 9298239993616737894484) (lf 8120885273) (lf 8120885273)) (node (lf 3187075) (lf 8707800028486463782924) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 14362001432) (lf 15944730714125) (lf 15944730714125)) (node (lf 33538661785629) (lf 1080963973643681844) (lf 33538661785629) (lf 33538661785629)) (node (lf 12986944728738600452128) (lf 936842187357421610) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 8560235087493820203028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 846777889042399280) (lf 1006706695)) (node (lf 100617059360903) (lf 116558702215196) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 136352327729216) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792233005) (lf 6272640657369000624136) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 702640716170477700) (lf 819734300642934800) (lf 9003001997752602951730) (lf 702640716170477700)) (node (lf 35737416622121) (lf 95662612267052) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933445) (lf 136354475212896) (lf 5704933445) (lf 5704933445)) (node (lf 8121032761) (lf 747674507178983436) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 117653515894808) (lf 8707908145663846449220) (lf 1220629)) (node (lf 66524279136281) (lf 1135024762163740716) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733373595) (lf 630578720997998600) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 9002776801278559600660) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 981897974504865816) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 13825065012) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 936849883938816056) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 882796790993518630) (lf 3227975) (lf 3227975)))) (node (node (node (lf 22541129293831) (lf 3359103) (lf 1044938474622779440) (lf 22541129293831)) (node (lf 12416524455) (lf 7896161312436369653788) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929432590) (lf 8855392024062220468288) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 8707628889501600137224) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 8855301925681393827856) (lf 8560199078488010473528) (lf 13892706443)) (node (lf 91882494649641645491191848) (lf 131948911951916) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 51132995510293) (lf 981902372551442508) (lf 51132995510293) (lf 51132995510293)) (node (lf 14020088513050675347516) (lf 1044912086343614476) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 116558702747794) (lf 105557411659800) (lf 9003074072938827055186) (lf 116558702747794)) (node (lf 136352328261814) (lf 8855256906177794457646) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555767837) (lf 765688908842614796) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522845) (lf 7231952420594004721684) (lf 3522845) (lf 3522845))) (node (node (lf 270351) (lf 1080987063388209176) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 1135023662652096564) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1062957271447494724) (lf 15906676933) (lf 15906676933)) (node (lf 3244369) (lf 8560136018197622521894) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 7674647268860702900266) (lf 155659)) (node (lf 4362346521) (lf 1134992876326191132) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575865442498) (lf 1135007169977614390) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196222757368004648) (lf 1098993765584724050) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 2885787659) (lf 7895909104260166680592) (lf 990907372917112880) (lf 2885787659)) (node (lf 128654538793098) (lf 8855220874082240544808) (lf 128654538793098) (lf 128654538793098)) (node (lf 12396716473473078771728) (lf 14630469708) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007157) (lf 8560136001704948105224) (lf 2007157) (lf 2007157))) (node (node (lf 114908697059465) (lf 9150593946049359642640) (lf 7674755365147364638780) (lf 114908697059465)) (node (lf 64325524332597) (lf 1080969471201902636) (lf 64325524332597) (lf 64325524332597)) (node (lf 5839151175) (lf 9298122896727891165262) (lf 5839151175) (lf 5839151175)) (node (lf 14093861976347205419070) (lf 7453367388276404027404) (lf 14093861976347205419070) (lf 14093861976347205419070))) (node (node (lf 6107144219) (lf 105558217064472) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504365) (lf 9150548926545760272430) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053717661) (lf 891794096455729172) (lf 139103053717661) (lf 139103053717661)) (node (lf 3195187) (lf 8117450179329202356244) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630683653) (lf 3260777) (lf 8707746001783609655338) (lf 4630683653)) (node (lf 15302197380) (lf 837755297698627612) (lf 15302197380) (lf 15302197380)) (node (lf 981897982089117834) (lf 1135009369000869946) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742795) (lf 8559919828922833928200) (lf 7315742795) (lf 7315742795))) (node (node (lf 42333143965709) (lf 1080943082922672144) (lf 9002857882564526833714) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 11274911784) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438020456222074355730) (lf 136353669906516) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513108) (lf 8707854069482969071624) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3422773267) (lf 11274616856) (lf 8707773037675025088580) (lf 3422773267)) (node (lf 101167352135830) (lf 131948912148524) (lf 101167352135830) (lf 101167352135830)) (node (lf 8120967193) (lf 9150593984532266614870) (lf 8120967193) (lf 8120967193)) (node (lf 3285391) (lf 747678905225494548) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 16643981336) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187741) (lf 102259682132020) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 111057050353712) (lf 843877) (lf 843877)) (node (lf 3473729) (lf 8707854076080038838292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 936849882931986480) (lf 4765048839)) (node (lf 1035927981128999046) (lf 131951865233436) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535388872717) (lf 963875879145537600) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623630434348) (lf 6936723444023752441864) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 85771571798148) (lf 954842291477315600) (lf 8117414170323392626744) (lf 85771571798148)) (node (lf 62126769446959) (lf 1116988373152940076) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327672045651) (lf 138555109113976) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641238713) (lf 765688905688498188) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46731190542357) (lf 138546786959384) (lf 8560226109981379395658) (lf 46731190542357)) (node (lf 31339638497305) (lf 1117015860944044076) (lf 31339638497305) (lf 31339638497305)) (node (lf 120960977551514) (lf 828737104602660872) (lf 120960977551514) (lf 120960977551514)) (node (lf 3457297) (lf 909808493555744788) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682637) (lf 1008922871206674456) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 16107044916) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 882808887433527356) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 990883183661023270) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9739988966106397196292) (lf 1008926169741606947) (lf 936856480001851440) (lf 9739988966106397196292)) (node (lf 128105521160359) (lf 8265105201110486532124) (lf 128105521160359) (lf 128105521160359)) (node (lf 114363102478534) (lf 8855401031261475225664) (lf 114363102478534) (lf 114363102478534)) (node (lf 62129454063665) (lf 882780298319101960) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842263877932630150) (lf 117657408552976) (lf 8707800052675719594040) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 100060658843692) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206611) (lf 1135024762163740748) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549869) (lf 9002812825677532119052) (lf 16980549869) (lf 16980549869))) (node (node (lf 3691192343) (lf 117653515960344) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 8265006131814288850990) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556749) (lf 846753702135431180) (lf 68725718556749) (lf 68725718556749)) (node (lf 3490079) (lf 7748461254658811691028) (lf 3490079) (lf 3490079))) (node (node (lf 778267) (lf 1135039055815114776) (lf 778267) (lf 778267)) (node (lf 11953940561512599404548) (lf 1080987063388209204) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876165) (lf 1062958370959122502) (lf 1876165) (lf 1876165)) (node (lf 3162451) (lf 8707745999584586399782) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 8117396148228301717546) (lf 1204357)) (node (lf 6510092321) (lf 8264925057125391384604) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 8265105215404137693238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388457) (lf 1062977062656868447) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 756683905725431824) (lf 1044956066809086000) (lf 9597722763)) (node (lf 26941055131661) (lf 11274715176) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353681) (lf 16912449612) (lf 132506252353681) (lf 132506252353681)) (node (lf 66528305913909) (lf 7748515291257270468616) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114909770817673) (lf 783712100156669976) (lf 8117504244514963456060) (lf 114909770817673)) (node (lf 93091568025198314593337364) (lf 13825065004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430126230) (lf 9150593980134220103758) (lf 14430126230) (lf 14430126230)) (node (lf 2072769) (lf 8707745985290935238668) (lf 2072769) (lf 2072769))) (node (node (lf 12550643867) (lf 981890277923356696) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 9298167915131978907694) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135028616763703452) (lf 990873288258060308) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3424565) (lf 9002902902068126203924) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3260781) (lf 828760191729549360) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 864776895462899740) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535388921925) (lf 9298167921729048674362) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726059) (lf 6789068426640514777096) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000833945388945089052676) (lf 6715398548333900709904) (lf 7748515314347014651954) (lf 81000833945388945089052676)) (node (lf 11745444006) (lf 136350717116456) (lf 11745444006) (lf 11745444006)) (node (lf 120410819158163) (lf 131955757547606) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135041812513980628) (lf 666609713886167052) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013707411) (lf 95660598984728) (lf 8707800059272789360708) (lf 12013707411)) (node (lf 35737953558581) (lf 1080977167783411756) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549304248285167640) (lf 9298276023513268551766) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3350935) (lf 7674593213570546450452) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 117653516156952) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551351550138) (lf 105558217064500) (lf 138551351550138) (lf 138551351550138)) (node (lf 942183) (lf 127550328922160) (lf 942183) (lf 942183)) (node (lf 3178821) (lf 9003074038853966594068) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355786375) (lf 3539321) (lf 1062950674377408560) (lf 13355786375)) (node (lf 26940786663433) (lf 963856087936237596) (lf 26940786663433) (lf 26940786663433)) (node (lf 59929625468997) (lf 1116998268757835840) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416036) (lf 8117315064743311228936) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154255887) (lf 100065222246416) (lf 7453367412465659838520) (lf 3154255887)) (node (lf 62125695672361) (lf 105557411659820) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327135158293) (lf 1117005965339246668) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 8560054939110678544396) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371656237074) (lf 95662612267032) (lf 8560280153176907939914) (lf 83418980840616371656237074)) (node (lf 66524816023593) (lf 1135043453861691436) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555817037) (lf 936823495659749384) (lf 53332555817037) (lf 53332555817037)) (node (lf 3293461) (lf 1044916484390125588) (lf 3293461) (lf 3293461))) (node (node (lf 121508719730829) (lf 981902372551442456) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115490054304) (lf 117653516156980) (lf 106115490054304) (lf 106115490054304)) (node (lf 7852630117) (lf 1062952873400983612) (lf 7852630117) (lf 7852630117)) (node (lf 3293515) (lf 7231925408891845099558) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061028098951421956) (lf 79168327057424) (lf 1062957271447273520) (lf 9740061028098951421956)) (node (lf 15637749897) (lf 9298239962830412316700) (lf 15637749897) (lf 15637749897)) (node (lf 1712209) (lf 8855419045659984740416) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 1044909887320358920) (lf 16175177961) (lf 16175177961))) (node (node (lf 18143082815497) (lf 136349106503696) (lf 8707854095871248138296) (lf 18143082815497)) (node (lf 133603213631667) (lf 864793387331960876) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 1135030259721961548) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980484285) (lf 7674674273965792755724) (lf 16980484285) (lf 16980484285))) (node (node (lf 14429642887) (lf 138546787024920) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 11677564974) (lf 103916399583387) (lf 103916399583387)) (node (lf 105181121531399715726983244) (lf 936825694683004940) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3309863) (lf 9002839851673342902292) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 756690502795198492) (lf 1319067) (lf 1319067)) (node (lf 116561454579844) (lf 864791189114060854) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047274567) (lf 990902975072010314) (lf 7047274567) (lf 7047274567)) (node (lf 3342675) (lf 8560280133385698639910) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 7305757423382114566186) (lf 1204363)) (node (lf 12953329809) (lf 10469408796) (lf 12953329809) (lf 12953329809)) (node (lf 99739700883462732043010058) (lf 7822284280641524072506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9150666052579048063144) (lf 6124949611188743929864) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476787339) (lf 783705503087034384) (lf 1099005860212703280) (lf 11476787339)) (node (lf 59926403964941) (lf 7084369471799921393704) (lf 59926403964941) (lf 59926403964941)) (node (lf 1080987069898670224) (lf 123159127523406) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 112434528969722038816768052) (lf 9002893888271801679880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936836693155233932) (lf 85767007469592) (lf 8560280145480326545468) (lf 936836693155233932)) (node (lf 31339772796967) (lf 15033172012) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885333) (lf 8855446078252865290324) (lf 8120885333) (lf 8120885333)) (node (lf 1974497) (lf 8560199054298754662412) (lf 1974497) (lf 1974497))) (node (node (lf 12550627467) (lf 1135012667535654936) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 864791188308672564) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 882796792805621798) (lf 778327) (lf 778327)) (node (lf 3326265) (lf 8560226080294565445652) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1220741) (lf 3408241) (lf 990889780730806320) (lf 1220741)) (node (lf 100617059377319) (lf 9150449837458353291292) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688581) (lf 116561118134336) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930667) (lf 7748299118475156291592) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81000834017453136398098436) (lf 8264925050528321617936) (lf 9002893911361545863218) (lf 81000834017453136398098436)) (node (lf 26941189365801) (lf 9298239969427482083368) (lf 26941189365801) (lf 26941189365801)) (node (lf 8929188018558074372242) (lf 131956025983066) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440393833) (lf 7453151215494289850380) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013756563) (lf 105557411594264) (lf 9002956971651933814852) (lf 12013756563)) (node (lf 35737953558553) (lf 1117009263874179116) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 9150666047623862812768) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260681) (lf 765693303735009300) (lf 3260681) (lf 3260681))) (node (node (lf 86322065875085) (lf 136347495530520) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 1080969471201902644) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 990889780932476978) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 8707628905994274553894) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355901063) (lf 3391869) (lf 909830483788398640) (lf 13355901063)) (node (lf 57727112241161) (lf 7822347314543632957468) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 9150512907644345892928) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 138554573168868) (lf 765686706665242632) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9731956871) (lf 8855274904083629555728) (lf 8560172056890246201400) (lf 9731956871)) (node (lf 35737416572945) (lf 116553870114860) (lf 35737416572945) (lf 35737416572945)) (node (lf 7852433477) (lf 1008922871206674508) (lf 7852433477) (lf 7852433477)) (node (lf 68727329366109) (lf 882782497342357516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 117108525670547) (lf 1080959575597105176) (lf 9003074068540780544074) (lf 117108525670547)) (node (lf 106115288719529) (lf 954858784151732270) (lf 106115288719529) (lf 106115288719529)) (node (lf 51133398229021) (lf 1062924286098661384) (lf 51133398229021) (lf 51133398229021)) (node (lf 3391773) (lf 7231925398996240449556) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939724) (lf 1135024762163740696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 138546787221556) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 945863680263340100) (lf 16443580645) (lf 16443580645)) (node (lf 3457359) (lf 7231970444888118886438) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79174032212100) (lf 954842291477086224) (lf 936859778536783920) (lf 79174032212100)) (node (lf 32438747504683) (lf 11274649640) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 9150593972437638709312) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506990739664) (lf 8560090965708674318344) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 26940249612297) (lf 7896134284241535614992) (lf 9003074058645175894072) (lf 26940249612297)) (node (lf 133053390676114) (lf 1008908577555300396) (lf 133053390676114) (lf 133053390676114)) (node (lf 134704470204565) (lf 7896161339924160348238) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664395965) (lf 9002839847275296391180) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1677910025) (lf 954863182198259736) (lf 1677910025) (lf 1677910025)) (node (lf 103366643826842) (lf 136351119769646) (lf 103366643826842) (lf 103366643826842)) (node (lf 139103322218715) (lf 1062926485121916940) (lf 139103322218715) (lf 139103322218715)) (node (lf 3244331) (lf 7674692292762348781588) (lf 3244331) (lf 3244331))) (node (node (lf 1269903) (lf 783712100156801052) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 9150449851752004452406) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 945870277333106768) (lf 15638257863) (lf 15638257863)) (node (lf 3277145) (lf 846770192460939306) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p29921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77a93ec639014e0a422c6c58d094549ee34a86e8a4f3086c1eb4ed38bda08c25e0cbc124e53b3e7678ed91da60a647854ed9a2de0a5476c4ecf9d9e3b7414e8ee8a04f0a8481352778baa183a93ac50f0a6d0fb61ec83eca4e708940478282a4e323ac52180ad16291dee14f877aa4df149c2928cc6a4d306240c28eb8a34346849348f1308823ca2934d1a124d210fc78b526d8baa0fc2935c267065e0942934c44523433c8478e84571e1d3986229844f087a44aa5e0c7d70e892ea65d48e6b01f63b6a5d4c0fd020238925cfcf49030a39aa4bace61030a3d024b2d1a112ca25d45cf8359175125d619f8347178125968d0897512ca0d044b35267807e058a765c26304ae3b2a932ce5b1cf209647584fc79f8e097c83a52638d160e0a930c4470886450a92fc02d24b1497611280950505496e35986890a0549662ec83f28ef7116c2ec863107b20894047802d05061dec1f947bf901e1efa92bc5ed0d611d5e4078756a4ab00ec1155253807608c2928c5e50dfa1ac2927c3d908b206bc8e791f9249b1f043acc7a70eb1492e021822ea493115c22c8e30a34b180c8d25247892649160718470855f198c1e282d101ae0aba921c6d50c82157437586732483217c430883ea47f190c339523d8b3612242d3523b87b211342ec83eea473175c3708650a46f08840675235830a138c0ac5233857a0284076843099ef0254140478d90b21e32091c1230c86191467b4123965a19045a8411d824607ec08e5231830a3d32917c03f045d48b616582e1117548ae071811a8d4b1734352865486430f0c19052298e761ee2913c5e3045d48061df9200a44b00a41f7500f844a089c8075223864a4692910c5e3243f00ec117521d813a10ba90dc199032a10ba90cc65f0042064c101521790264856430875e819f038409040cb819600540675211813a10c28a8d08b088241fa750cea1226e48448944ea19d42110c2208f269d43454422d8f1a9d2b3a5475484411d41484e0f68104a42311242208f10a41f03b4238520d813a10ca905d20b226e1164793520b88ae117478851619e4a458422d9132a413177431a8658a40f166c10b92010b4e48163d888179032205a901c21f0241480610b83d2a3ff00e48158020a3fb1b640c8837087f301041fc51fb8d1a050c17e41e381c2087c08c41e183c207dc0f151f9861613ac095815aa3ef17f402784068e77216c39d51f5822602028f9c03902c547c608980c6a3df04dc8f6c03903a2058a8f5c1d7019947a607880c8a3cf1b7c22e8650a3cb1c9c3db51e38e02196a8f0c5c30b7a104a8efc6df09d21a828eec62f0c99476e37085b0a3b31eec41ac8511069475e08880c4a3a71b84350477ba3a61dea397c72f109a1a828eac179065d1f3e3e791d390b21eda8e8c01b002a01fa8e7c5db005e13ac1f951cd89ae04b40ad51c782f2145a3aac83b0ea946c601e83f88ca707ec15d416d8bc608b20b3c16d002e059a043c09b0189021604380130109193e1f291b086531804137832900ba093a2d8c6530b62193a8e2d02b02c546c631c80a7086140ae09a813304051e3e133822a801303d400491c50052008c83b87798bd208c23b8d1c70ee103661f085e707f1002607a80d701b203c43c78779238a00a40138f4d004608c42e880290bda008c06780c903a6074404d809d20e6416c8159001001241b23bcc779238a00a401182310bc617b48a44779a38a46c239bc7370ef11f2e3bb880f0f9546c601480271e9a00a401180cf0192074c0e8809b013a08c481585d70d1e178c8d89141220e40b4004c4450011472e434883c8f8721643e747278e4e1f0a003c007000217e411c51c98f86471e42c88288fb721143ed43fb87c20fea3ebc8590ef51e7e22290728e671cdc3cf40098012001c001829d05021dec3c087270e6620cc3eb865108421b84898502b8c6218bc815478f81ea1e3a8e2c5ef23891fd639787f4a38b0f8401183f8a387002400085f7080920ae307872b8e5620aa8e0c60f0b6e1a6a3e2c72b0f891e3e011878f237f17bc118478f8052009476f47738ee6216c3c751bd8f9e216441951bb90b61dca1fdc5eb07f546e61f085e107f10fee27f83faa36f0f841fc51b58ee6216c3be51b390b21dc28d8c5e30bde44b23c8c7910eff21443bf51af8bf2183a8d6c109235720543a7c8450e9d197e0b981770041196e32f85bf0cb546a60ba81710041469e0cc854ca34b0184127485d8f4221a442e43d1877e0f428d1c13705f91ae603c807b00411ace35c85c10d6546868cf91a106a60cec4bc51a1a33e2ffc19c899ca33f0d3419b834b1309409e1528297204d277629585290a3a277260fc38f183d4676337866d21f5466e09b91998d160bf28cbc1f903fa077a8cad19521ba110c8725195888e116486b5193937e33d42928ceca32306540cc8432a31f463c874845b21ad463e224844321c1463622d9100a14f46348c790a7061243c28c7c30f0602430a8c6d0ad219a0c1488e518b83f607fc0ef518989ca13348795187864a0d9a8c2c5c705ee09428c1c19706fd46068c0866d0cd2419a8c0d0690cde448a8bed17d22f245fe648848911d545f6649917b998a121447a5179890611ec64f517780b201741015175807a0ff28b9c03902d545c61ec84e107d945be15382a3053a3b3a8b6c217079d) (ReplayFast.packedGroup 6 0x20e297ccee51dbe10fc77052f7888641da97ac41b25e7199423252f1807e08c2977c02d01794bb69768459088e41b2976d07308864202975c0cb1db94ba62b685a6a5cf1b5c1b952e58c6e0a32971c5eb07f94b8610892bea5bf0f4496ec6eb25b720843d552d9807a0fda2a0c6d90836150296bd1a906614b562a8854f09621662969c48905ca4982968c01705f94b3e2e082fca59b00e406352cb87a21e1408252c981be0482963c663059e4b1694992c3909219ca957c6410aea063c36a841b0dd64abc2a048658dd61d9e3b38864a583038c09052bf8ad2191c903d2070b4d484e90981b8a57b180412652bb8bce0fd295cc5e904594ade0cc854ea56b198423252b38c061052958c6d50a814abe3d3886290031d6440052ad8346153a94bc14f036d4a4e10483d08f0b1d443d842a987a20aa43c287aea4db00d4117526b81c20ae2930c3d1240b48142d3525f904619d292cd073089e3b92927c09d019948d62268edea467485c2d348498f662122916c035244d02068fa8080a44b169c40b884695472a84551476382121d3c3b1520b8fea1ef2903c6eb1027208440951f9a0ae3ff4824877b1db546b610a8485016246b42d351f580a2014c1014753820a19cc3a9884880fb006c03e51e78bb64a5a8efc03504554706773909d053e401a8b8c1430d1a0bfa8b6c8210dd94586055811c904f08944134ff5a4d60932352c5e50d493fae2e991c09db30f949194cf795423fd2434c2a11db1219e013923490c3175c8ef485f8bae479a42dc3bf240d2166905916090ab0b4c7f54851889249821e2c45b24bd0d16014926c85630f14158433d868a0cf2426c2e3245921161ec925890870f64912483b805e493a412c63319ed206601791f8901f00c48fa43d3877e0f4a141c22505050a16112828485030894140442587ba10922d3c59b0b4d10061ed8400880f0f6c203432387860c8a11dc223047508de11182368473088c11c4235844608d211ec223047910861ee842085e7089c17942f1844e0bc2402c3bf22d90f3e1df83ce879b0efc1e643cb877e0f2a1f7c3d907dd1ed6017917087d70f641f543f387b20fca255c3df0955100e1ed8402880b0f6c202440987b61022253c3df094d12be1ef84ae89530f7c25445418b3a1502232c5a108c91ece3da87b28ea71ed43a941f5903207d23b2c8190ec91f8640c87e08f4f2064402475190321d42008c7a700211d263d387488e871e9c3a14731901e1cc2406c80f10191fae40787ea9047211442147df908a1f7a3c2c8450f091e5e42a87969043218442f480390c2200a3d1c8610f451e5643087948e1f21a4387473590d21cd23d0c8690f411e664348798903f20ec426480b9076202a3ffc83b0ffd202642888088fcf21443f347d390a21f4a3c5c8510f151d1e42887468ff7216c3fd47e590b61f923c4c85b0f111dbe42c876e8e4b216439247ef90b21fba387c8670e1d16ee41185ba903b20842dd4811903e16ea3b7c81d0b751db641285ba83eb1dbc0fa476b8eda07d23b4c76b03e91cd63b481f480231cd400847318e620042396c72d00211ca639480108e4b1c94008475f8416166c2d3881310c21d7c0c681b710be1b5c374881110d21e8418583708783010427d83fc86e30f041b8437387820dca233c5a108cd107e1ee841e88470f74211441d87ba1072256c3df09590f861f09292a50f09a4943498584d226128bac3e122e94a261f39288a447180c911523d842a48f292ec63324b9486e1f2921aa43b0f9490e520d87ca48328e7c3d9239d478602b91e0a3fb0f048fe521187ca48428fbc3db23ed0fe61f083f8a3630f848d852ab8b0e469a3c7c03f0f1d4aa61f2917487ef0f841fb43fd87c20ff21fac3e107e910d61f28434885f0f94217442d87ca10b225ec3e70979130e1f384c2882b0f8c20a441787c6105a209c3e30825103e1f1840e88230f8c208443187ca10c2219c3e5086513061f384c0a3230f948c8529187c64a42953c5e9243d4a962f6922ea54700f48dc43fb80820fea3adc8550eb51d763ae81b6a54304e40b5529f805e0fc294ed24d07e14a6e2e386b08f3721543cd529980d639aa945c2490496004c94552978d3e0fc494ac7bf109d3ce6095893295573ce455547578eae213a949c5e707f94a460308603082d4a3e07480e500410fc61ec83f0a50b3d5483281ad1dc93fae16a82d711cd2a8626484e309be3e321a1c3431fd624bc19f8aa09fd70d549424343931a2fd41a18aa49e734a3c79c84eb1fd54a3e26b84d31e694a3607082baa50f00d4943928b8b7a08ba89cc4d722712a7e27584d72275206e105881b036e1d9e3da876692f31804311492b8a5a14a428f89d890a721544294345868a25e44968341125525e61ac8347153d0d161ad834506ae25e2925ce8f1c5e06b47204f238882116c79151638bde492a7facf95099644fa5ffcfb1228a13548b1493387b200bc0ac924d07e10cf6499833c95573cf47fa84d51fe12a8e83c8f5b09aa42524c2c03500aa01f2413c631011e16ec14088270f071e9c3c1493392660d5419f8aa292672aac1a18bfe867b2614499833d13394a2609c84c0a50f015412742ef844e0bba25fc3e7097d4a164bd833d13194a0e2fb804d0c1e01cc940c8310e83203c3a051cb8cea1e1e8e587868563035c158527f832e)) (q (ReplayFast.packedGroup 6 0x1c2a4ac5e925e1524e31a842ca923015c208548f83460e02a17c62f25f31764a1752eda5da4be2a46ceb71e9e110c7a652b380c24aca9bed37d1489522e98d860ca9131754a43c6c704ba183a9f0c26327e9243e9f0890ea78f174c9e3548586da0a42a41c04f047152063009462a8ff17fc209547da7c6129aa3dc70128e951e63608530a8ef14fc66e54758c6e1972a39c6370cb151c631a8430a8df26d42978cdea8db18e4219546b8122112405c5469811a1c92a33c59103321662a32d1c705f9516e048862f28b510162fb804d080949ce318829f24e5518e192824ea8c317e49a5545f8bee183aa2ed1bb0e51516e2248420a8b30c9417e54578c8232b2a2ac45b07dd514e2df85bd08d2104ca28c01b08611e2e11c82e90f161dd2a27c01f019951362a19288a897207c178881907321a82984c2092611512609886870959511e37d85e50d6d5116220862f0ca1510e00782f0a88318d432e543f85a208e29d7c38d15ad215e2f293ae8f671ecc42b543d88ae2112a1dc469013a150c21754398a7e12b2a1bc7370f8150d600d80c8a7af00c49eb5433802e50c600f80c6a85f0fcc8ec864ca85b005c00f80c8a8571c0432e51d389ae1a0c8e942e7855a0b9aa14c6c30d3d509e318885ea84b01c4a11d2810c191b6616086d8a8430b0c16c8b70a83f17dc30648a3867e228aa0ecbf5068e311aa03c189280d506e2ee86790cb1506601483f1245201c2a0bc1851355505613280290f821ee43a1872b00e60d1c93b54138b7a494aa08c34706b22baaa07c79b0ed150362e2865482cb07540b247878bca1abc2e4865485630b449a387870561502e31a9210a813179437d86ae9e7313ac79c5407809a01ca5adcb5b176950163618bd0a807172435854018d1204e427b84bea7ff004c00e8168a7fb01340c18072a7f7023c05c53f98a4e01ca9fbc639014e0a4a9fac66b0c194fce2f793e6a7e318c43b75193a32633a40a089b6a7df099c91753ed937e4fa69f48c0ca32714348c985230a4e26ea9f5c5c508614fa619f834718ad4f9e02191b6a6a704ac185935327cb1d5c43353538ba60c2c9a953e38fea1f224f1c9e30aae27a29f0c5270a5e241a487c90b110e149448753aba756183a9efc879068221ea9eec18500e54d4e34293c688fb4d4c64f847d11e54f6e301806104a14f662f083f8a7af01fc9eac01b018d4f4e0c48072a7a311a432753cf8bee10029e6c54324194f2e02b8414a79302543198422a78f1b04271869ea2eb17ac8ba53c58d121aba8bac4f922e94f0e31a8654a78317849cd53bf892a04829decb11067e2bd29ddc5d10cd619329dcc5e924a54ede01f8ed2a76b023c05e53b3803e05a29d8c6fb0d654ebe34486fb0d6d4eb604d828aa7571af41b353a98bee101e0268406a74f17dc93b53a58bfe10529d1c6c517a14e86343813109552d6e5ad82cf179d4e7e27b939d827205a25d0cba112d20cfc5da539b806e46da9ccc68925114e5e01a93958bda08ba9a3c663268d4e4e9c98bb5071a2eb29c9c393073e306a9c8c7990f511bae36b86eaa71f07ec238538d8c6e1952979c0db25e54e2e025802900e648a41f65389834615329c3c0dd01be00823c2c78507a54e1640986ec90cb0e6443253838a5e149469b53818cbe14628ffc09b23fd4dfe04d80cca6ef1aec1a386c89d0f3a1c0c28f7482474ddc0918b4ca6fb11fc527537b868e05bc9bcc6bb06454dde0918d410c8e33ca87dd37721f61b148b553778d821b1c87f526f935649bc65a5365a6ca26ba9bac6430dd94dce0bc851aa6e31b549035159a2b232e429789a6a2b3148c29289aea2574684428912b08b645620a0c52f232504f60a0813d04054dbe322864116ad4db64a7864112954da69b4864513dd4dae2588512a6d3191c32189bca6cf14ac65753658a522692536c5690ad6158c53653638026006c06653618c2e19fa9aec20f26b94d7e10e858b0b594d761cf834b079d46160cb82028ed746143b54d199a3234fa3d1c1cb20551b6613f83890db206441e883730f461eaa9adc09b26b14c7698e83eea6b318dc147535787664bf29aac21707a14d4e23c848511d920f641e8d1999f211e468c483d89063252313c70f1079189631285bd0c4d484e10387510eca484a8d5d1ab02094d463ce83208e9f1d3c082534f806203123b1c4b10a2d06d63b181b4a6934d240ce82f8a69b00ec064534b809608ea9a4d1fb0a994d1e1688672a68b00cc03f534382e20cb23efc7df10294d060c9815f03b54cfe09b82f8a67b05e428c533ba51e0aea695c5251a554ce607682baa66f483c93e9322a66b153c0ff8470a6670d7c9934865831a1b5c43281b8a66317541f7532f8072021a996c7670dd11d7e2b6875ea6570bac1975329847e0ada993c23f0576080419853258962471a991c0ed05714c8605c931f8e921f0298ec60f26371cac3dc53198466181c13d531783fe048298ac03707ed498610b9260a62704dc0b4531181ba047a8a8d15120dd4c3e2f6822ca61b08ac1168015261716fc1474779806a1de2984c3d103724c1e3b287b0a60b091c17a8020a607178c31153018326065435c52ff81864862401c18d10054b9e0c981950041200e1cc92e68ed70cac17e474f8e9e1daa3eec8030fb920f641e8672a5fb065c1c052fb8326057c0ee48398e92) (ReplayFast.packedGroup 6 0x53543b8860ca723083c9c84c6f98fa266c2928c6eaba707fc15d55d1aba2227415f88c0aba30b0c16a8a8e92bf2214161895eab9f234c1618b62ab9b23d41618b7ca6cb0b6446952f5a5ea4d92ae5cc4505822df2ae4cb9912be14bc5c95421a842239c16088c0ab8f332c662852f1359571647a82d91889570e16982bf16e1570647a82d5156955eeabd8855113956fe2588500a26f14bc5e84fb38cd644da7d0cfb31f4154465bd895516ff14bc5bf4d21aa223482adecbcd0a5e25a27d6cf911f5a3ed27d9c66f0cda3eca7d0cfa10cd63e7aaddc21909320482adcc221093156de00a801b01054f5600993d4ab47568c57a8337162156d61a58a7c968b2b64582834b1281251e5a295b51292148c4a355b58a5e149c5a14b45929a2d3c2928b44ab6750dca5555b1838a0312ad7c441108550c601c9430904f0ab441355ad813207140665519aa32229aad5ca7f05c6229aac4c4412b1156a6591835916094e469bd9391079d569e1a0893a959f0b3c56755a594fe0b845825597ab2e2d4aad1c33b069a2baaad0c2d11589567e2978b0cab3b026c15a559b83ae142aaccc93f05ca21caacbcb4d0a5e252aacac5f90c19564e1568ac4ab2322841728ad6ab1f080408c558da50201c2ac5c2cf158956260269576ab0f0b94458558585a22b3aac1cac105a22282a18c1d12862058a561cac5059e2c1244fc89f05a20b3c452489f95860b9444f558183ae032aabfc2e51165499613192649413054450447758e8e1dd205fc0f9114d02ee05f8003017555de0149576aafb015ca3f557b85b20b54554557996422c943208b14912755e445282e1112555e617182e514f955de0389575a452210a5abcb57129e14bc5a84ffb9ff6095c759557381c20ad2ab8d5712ae60d341a589ecaae72f441ac8972aae3320c5df835313352b361668acca80b0ea46245035a06a0c3ca024b03aae20e7c1c38b02aae32bdc1c98b12aadf3c142208f00aadb0384ab5c219024155a63358b20aacf110c78555658cde2c82ab1c09b019155865998afb071a2c1aaafc1f703fe0462796d14b22be110c796555d864e04ec17e555b87024bf40cf80ccaab300a402594d529ef53dc0385557822600c4064555584320762aa9ca831572191c55f555180ae104aaa7c6852a9b04ac178554ba9160fbaaa4c03f0455551e10c8118aa0f04aca83554585be2c3aa1fc04b0f6e1f043dc91b30e861caca1f554381460a3a8e6c4d723994c762ea931c8283168c0a052cb84264b2a413c29f104d50a62e99428a9c3175ca70542f805a51528e9c31323a54f86220942ea6e317449f051ab8ab24dc2158c66305611dae02e876a8ebf0e4c3af49dd89be54ca495c92b13b9085610a91aaaa13156ca8454b9805a52e2a1cc4d1287152ae2ea929ea91317e4a445445805a52aa9b3c5d928894bd629793668a83036c97a419183221502969c21525a554de14f953690af13bc42b551f82ea547aa30c25f28c14ba610592e8878b0f641e2434587b20d12412c22510494e6627b9398aa8307dc0ff811eaa7f0edca9ec3bd032e0e0aa9dc5d5108554e601e924eaa6f023c3188280aa6b13841f855338bb60fc2a98c543086554ae15d828a82cb00fc0b2416ba05605aa35dc5852a550c8635d8320aa5f178c13d552d8136025c15c44678b4e1f7c233552b8962469aa94c01f002e04540e780c6aa4f08742d6552583fa07e40ed552384f20212a90c05b0405547e1218330aa3b12142448c92aa37086406f8202aa330b741728b049f5b13942758facaa2f09cc04255158bf208e2916c2772459544e0718202aa231af4937550f90121fca51cca3908ae11048884a39a20a111488049939472543c5dd814d1325543e0a9814f12cd28e648d8a1d02a228e24eec9dd13d227742908d2eaa1b18e40538587086548f69dc867ea3570b4406b8489235648f2a85c09b052154260c7820b0371541e34282eea87304b4a1c532f83a24cbaa82c5ed04ce08baa81c5ef2a054ff601393fcaa0713141fa5501830a2692936c26924d953fe18894048d3f135c34f54fd84d24e5aa7dc26722c553e613691628c931eec41a8648a9ef46cc39c54f58b92170432e54f3844a0a541568824a9e3026c147549b8e861f32a3bc4cd087e51da4b7c96f293625c24b7c5230a5e25baa77c32505f553b62f391b0a9d717bc92954e9899234729f8c2250ba24fc2967c137259e4bc2a73c2fd070534f62ab8d3ca9cb094c8b154e3a63649daa70c6df0d35537e1b6877a8f170ab43c554dd803e058aa6dc13702c5536627d94d78bde0fd2a6ac5f90096097c11c54478d1613f4a2354d380d602daa68c0550105533e2f593e6a99b1a2ca65c13705fd5326139926ca98f17b4a6054c5802e3b4aa61c1a502c5530601a8230a76b4ed498f8844a97f329c2928caaa39b1a0c3ab91cca97b110431787f30fea1f4c3de842300062112397c72f0f7952ee2f383c0a973110c1f95427853e509aa5bc68b05fd52d623c847f137952ce4d98483139552c696d86e6a95f52549dc81daa95b17b492954ab88b20fca3abc7570d4152a69268154a94f14cca52c7fb0f71528e1e9925fa4be1ebaa50d2db0dd1527e1568238a93b04e4261549b8a4e2fa2a4cc13724cd512e342812b07e21edc3e087bd0f1a1d64a25549784a64ae2a1fc60d287e))) (q (q (ReplayFast.packedGroup 6 0x2e344ed967e9307256cb3b89832d01256e5c78b8d2cfe148c4ca82cf12b52e36297852717192e3eb3b96810a4a2e3a4c9c9931f41446e88d866b22313aa62218f929d4f19049034c23984619bc3358ea898473a9c3368eb0946728cc5df8c23072228f2b4ac5f726e15a4e10b820b0422246a5eccbd317b22f32b48c52d0a4e329ab47c9a5134e147c4d7568daa261262b45ccc719921a545e6568992ca5a1e99e9158ad0b007c17f558f83f2563ab40d68113d9018e00d8013048646a40315683a1aa3d9418590a2ad0326741678960acff279cb3f89988f2b1e543d5567f859e25729c0d15928224e02b2fc1f92cbd59f64cc8205147549be28c9159a2b249bab3ac98d1a43311c2978c42925724ac97a8d2098e30d641a68968971f2e3c1678c70ace759d46214b8dace62e32b3ad67519894c1e64982cf16ed06f61ce8ae3260e06f2b3dcc45188611fc2418c4aacf31f343a1807497671764abb4a13873a0e1c5094a339466289c1c58bb294670e741c38a32ac9f0824b2756779a7e31fc1678b94aceb0b3c5bd56739a5a0b3c63656718d16495aae0c099012e080aad5d5ab2b81016e02d841294130264504566f8146080ab36c1bf019959ae4c682c112a94c5e0fb9316acd30e9c1d68bc2acbb07e4b2e5631ac620b0c16c895290bb217437548c3acd2230c16c8b72acd30b0c16088e8836f1b542b0818f036d599e2968cde8f271e4c18a4bd98ad215645ec566585323b5ab31c36704f5006600c8230810f00ec04349db8a46276ab30d66105460a5480c5661a0260a648695027a04e3b3ab20c52b12812b8e104839d079d2b76b208b04958f0ab4563476795ba106c57141b7836e1d9c93d554386fa550c1bf565f84020482b2ec201023d596e2598516acb307f42a65657a2e2471a4ffc2cf13fd595656482cf1615594e56b82cf1581559e88a956722113ea67d484c71f2559461d58a02ac9f15c434986412c9b0e94376964ba5b60f3ab24c5170a2605dc209564795a62c12a08c3e707c6144a9ded4112779591658f89410a4a2c6ab21c23f0ca528260e380cc922b282449c894502a62452b01d6032c8625342958b4eac8714b42948948ac072514b018b3a96d72dac16188e0ac832b1416688a691cb23941618b6e81df03bc1014acd842e0e74566563f8c8e58a2b1ec5630aca2cca3eec34b17a11a5e04f828e8a83333c658869717a506460c887dd0a8158ee97a8cab0a5a331a5bfcb7f16f558e634c8bd088cf11e423356378ade1a64376561181665842545ca8b05a60afc5b54a8b95160b04552559fab3e24fab1ac52f128522f616088bcac6717bc2f6914a91cb239445fc2c1117d58c643a82c110f548161078569240a4d720ddc14f037558be2c392b695070534541562d815e2812b15c17906652a0e1d58a82ac531a54b145627874e589ab14c56d25d20eac9c256278d2a204a535d62714d6289ab13c14d029e2f92535c15114d52826b138a091401589e0a6814f15bd206e40d85a6916b0b1416e88b49a3f14bc68f5625809a4ea4a4dd49b00e1576644882c3143156aeaec95aaac470b1416e88c2916f0b1416e88b6ac430b1416e88bc9597588416e82d11595588645f82c51159587e4cd82d9110958762968cacac370864a8956198b12142ab0bc7150cb558560b783208e7701c4394c73b0e512b362b58805a40a201245dc8bb113e22bc5668b0eac27572c561cac3164158460a681baac1f24fc49b82cf129558364d682db1319582e0269609ab1a507a957cc09188a0d046654bcb978a4abc5e556078a5e311ab02cb410ad22ca2b01c52b0a5e2cfab00c13f040545b68b687aa95a70d2c19f8ad2a31f463c77e8ef308823bd2affc6e50dc243e2afec5fd081157162208844ab73068c0cd84c0ab4b2c7c4a0852f164555160bc8330aa33007403f5233ab8a48caa41c5fd290548cea8c8b20a42f577cad28b2091270464adc811c8ec3082c2ad92332a1107963b081bb837607940de47618d2a1d843b2885310c649ec37687051125204e2b692e910264dd2541c56d25d2485c0de48938cd61b2242ac85511262a0caa288aeabf749dc98d83eaabf334fc4f689838a4a34ca43cc87905ba260aafbc9a118760d6464a55f5988a302419f89aca8430b6c16e88e2a1db0b6c16e88e89fbb066c35c4eff83ae0ef277dcc1921f61b041528efa918f2e64161891090f33bfc4638877067621e2463c34706a6231a77fc8db17a20ce44434c199dfe0a9487f4ba7911221d40a688b49307260c5e88ba7068e25ca4c1cc1906a60cec4c14c1998320ce44f648bba8420b6c16e82c511753a168ce90ef0cd643b2726cfdd1d0a09647264fdd84c6095c7ee55d797360b0c48955c5abae5712ad8c0992b6157ce04e80c8aba3542c1d78086832b06540cf83baaaf7574416e82c505ae225242ad57b10aa0b6c16e8898abe309cc8ef5511aa220b14ae355cbab960b6c1628b6a99c333843218ce4abdf190c62c55ed8c86191464b55c3ab860b6c16282d71511578eaf18ab5057e2df2af1c2c505ae2a2aaefd5df2bc557ae2928cb6abd3068c1c155e7999a191c64955c3ab862aa41608a8eabcb018412655e3956a0b4c62255e1a45201daaefc2d705b62a92aeec52f1989576e0259576abb30b5c16e889aabaf0b7416d88e0ab3b0394ace55d58bf2) (ReplayFast.packedGroup 6 0x16842cf804500ae100c6f840038b4216742cf859b007e4cc46c095fd2d8e38642ea92a71ac236ec337848b0fc61f9439387c30fde1ee41f78003000a470c20f8df11bfa0f8c02b809d004204e409b8e0f1b821a1c25752a7ad8e386495396ef84c636eab63c03f244e48b412992a71ac14cc6b778d61005a113c01f85a10b3636ec07e848d2d8e1f9413b87b926623862b63c02d089e16842cd96c6addf00b4227803f0b42166c95380fb04a65b1e24687e50f7248ecb638e1aa54f00fc01485a10b365054b7780710096368c9538d81089e12343f287b92a7638641359226a54f00a4a0a96ef00e2012c6d185a10b3657f424687e50f7248eca9d8e1b1c3209ac95355fd807e112c21b95fcaddf00fc2d0859b0e7a1f9c246844f089610dc6c095fd9c2a37f40e9924ea82b04046dd44238c5e108a9a5c02500e14b4e2fc804b0f6e50548d9934a900b15b41d292d28903085c402447dabfa11f46488481191151b6053946caddb1444a8956eb892a038415d96e780c25b9a9c7d38f0b595ba68bb8250ac5b02c4b1656e78c06104ab1cc5c50b7e188a2a0c5412c722f2434a8caeac731a4cb1c51c9a392507ab72c0e505715b8e13a816cadc309bc4bc55918bda1adaa10c15f02c24a3a9dac5dd0c394cde38386e69553128c99b4a8f840211ca544c42908e9227610c95550e02076a03bc0e32ad501d603b800100e91d5e2ed88190d0a1d5a44ac45b27690b3644a8a8f113a0b3455448998cc205723c2d3930f09225644c82e5059e225244cca8905a222627d6d2b3057530b68b28a9f1f591e166248387185904163c28104983f564457349058b8e1872471c8e328420b9416c8b3c91c72414471491192220b645a94bb1983e2ec456f838715f92ec61cd83891761307e5858c1f1775241648282db11555086585942118cd45968b2914899072c448768c82a943501456c8b05073e2c92a02d405176a0e8c5e95405873650129b2d365177e0b74464536585b64d927a6cf4d20e6426c2758f54a81b16f4a0653af95aa4ebc57443f780820fda9aec39f29424d72b2bc58f0e055826b2b91d4a5874604830415da5860f320abc15d000a055a232c04d0cd61744131960883db07b423256df825a04ac85b56dd835e06cc7a55535804e54d2a17c5d9285d474e2eb91d28ed704ec3b546d9842e1b627a9c1d31ea558561a39614ac6717a4b1949dd80522772af2c6032bc95b6e1d99182adb3331465f855b149d3a8682b904908b63b6a67bcea119ee113422a843b1e1d3bde77b844d08aa3bca77bcef708b64362b6bc45908963bdab6ac6c50d8e427ab69c1130cfd5a4695084df09c23d6a593cb27165a11fc5974f21960e5a445034cf799ee10f4227912e99ef3c5c21b8f20954333dc55084e1098e3eaab68c5dd0cb15b3e2f3939aad9b0fccb65c5772d9320243dd4f1b887e3c6a8b2d16509aa3ed2b63c5e9045d5b16229845920dd3d36b628f5b09ca3d32b62c4e909ce41e2198d58f06615b0e5228a4f08f6290ab60c221092648aab5fc0e1023119c633883d2a44b489433956bd89da535ab46c11d2abe563cb464d17a5860f4a57cce6b20aa097c7e14a85960a216c58f4a7d94fa24a41ac8a84946311ec68b484994622be2338c8490ce15aee96183d0ad7313941f9569fad3e324ab5bc2ad1d2d55667b38f7709a63dba74ace95086e11347524eaba14213ac7ac4e9784be556226bc4d709d6135487944d7a1c6135c86d4e3f9d2e38ec71f84d31c893a5e74b84eb09aa3aaa74bce9f09ae3a5ab5ac6850d415ace2268bb2a54341e42718f4c9ea700e427892a09e9f3d3c7aa8f4d28ee3d4aa27c017289d5ac66568c9908fe32aab57d65f262e0484a89805aad5b32d429089aaa2f345e464856ab98760d544d056a988f23282b4ed69d19295a9e55b8ab30a5e24baaf0c84300525782b52c02f09d6479a7e4c04d00963f22b3fc68d2cfd2be657c8a3aad4726842968c94ac3b332cb0e89acad2710ec226906c983728b451a8b05072a306ab3ecfff053e41a28b7c29b22de40228d0d1a12cf94ef69de893ea5e7311461d92938906310a92fcb1708f62c52610d25f25251f7e3ef92f295f330841ca8b0c945b28b41d0838b15f128b650283891459569e9de95a71299599eb338cf4ac6b58d4598567dad2659f2b33d66713755a461c583a115f55a3e1ca8c1c99735a3cb488caf0a4232e28bcd179198956a6ad48940ad43083c104891c9f4b3e942698f8ea5eb4bd4b1d89aaad3f11fc644497d86820d644be4a31ad3e28c41c48a0aad3f0e841c58afe823707e4100811aad3b14bc4d051118a5e2472880d111089610e48805111a22210dc88251a1ad26083c1048922a257050c2834ae38ec616521b8c39f2d3a2b8a190c32103d60dc2428d1a12256214422e8459225d5a762ba916cad373bdc07c8e82a52f013c11d485d8ae64a5a401c85d10055a6629789bcad2f160495b41b7875606da0dec14d03795a06a1991f2a1e343c44c6567f82861302afec47d11d54f7e02795fc91d300c403f48db91b64f7c1ac834711a9236e4748887067e236ab3bd33d06cd57e609c8500a1e30d4c5da50cda1e23db418990cca40f179432a4fdd833e3f725c7c22101c6124c08f4b8d8b06265a4edd3071875260eafc898313b6279a4c1c52f0a4e34b24adc95b1306)) (q (ReplayFast.packedGroup 6 0x32d23f4c90d0d26242a3f3c0a508651f8e6548cc30d2633023e8cd130d263452245ce0b07ea134c6f243c180063674b7a86690b42167c2cd87d10fd20f043f184510d82136c24587e70a611fa62cf859b1bbe1b0426487f90a610f063e8848d00061fa427184c9078236523f4c0030d82367433485d30fd21ffc41794e50c251f8e70484c926611f466ce86690fc6367433487d100061b04b7a85d3091a114422a96ff1bb637846b893cd0b925c1c3ff882f0c26094c90f56ff9b3a1154228848d2dfe35ecb80c4ed07e95bfe24691b0adeb174cb8156f180760312b63c4db1bc14f9e40585789a1316842cf859b1a1a1c6c6844d9d9b3a12349f347e78fce1ff2998d5171c111fe63fc9522a54f138c6cb52898c6a17326cec0030ba64a9cb7a92a72662000c6bf928909a6548c3f887fb1b394a262e992892e0a37ea944c5d32e12106470685d31c265b1c2a185c92512366c01796feaa2f548c3f887fb0fd1543e016841f0f9e0fba998c003091a4cc421b950f0ba65bfc01792f11b21543e31a865928f31c4c32e53318006174cb8046338b42167404a863308494a9e6f392a7277235c2953c48d0b3a166c9539331197a324421e80b308a6376c5268de10c6a161c32e53318b42167499886351bb610f46448c8f248e5a5c93853318e3e1962953c59d0b362c5458e8b1f087a114c6ed8de10c6a15fc32e51d78b8a19623f2c41d266210023e8c5a10b3610ec20e848b0fca1f426cec7e909b613242718e13108b38347a98d9a8fd3167c2cd94788fc7166c953448d8bde1232247c5812a4d12362df80030b42166c8eb96f1091a17a46f38455087635c46ed93cd1bbe36743f887ef0fca212ca878845091d12362f496f123ae000c2d0859b1bce12343f487e3108a122aa87c0f10b7e4f346ef951701951fa62df87c30fde10746ed93cd1b3a377a246d1d71ae2178c8eb8de70006166c2d0950f091a1f8c3e1841d1bb61fa43ff96f10b823794b83c59f0b361b0429884c509c613246c6944d1bbd543e8eb950eade3475cb7885e31bc95bc68eb8de100065bc422885e91bcd5bc66f085a10b3e166c36084db0a621ff43f3848b0cde36b28ebc0030b9e5bc48eb85e92e0e5c262259700ae0f173c7099703889a5c02b7fc59f0b36137c36096ff07e15be60d280caa3af5bc400185cf23ae5bd62279700a3af5bc400185c30b7e173cb7c970309a65bbca918023005200bc3f887f50f8a1ef49e783eb089a10dc2f48d9b1bde357c6fd81d32dea027490880210266475ab81c5e92e055c1621b9700ae07000cb7885530b7e5c0c22684372d8d5c0e2e797018b3e166c26f86c107d65bfea528530adf3173c2d0859b0bd235fc226866909161f943dc96f8adfb150c647441f8b42167420f56fb8f7a1ffca7c56f18006173cb7885e309be11342d0859b07d61ee43f2848b0cda36da944c4f125115be626f83eaadef13c4a2644018b3a166c20056f58b42167c0228057080637bab77c4d32ddd5bce90583f0ade3178c2f48e16addf0fc49059522ad8f384c6bf8dfb279a3832a91c59d0b3e1a0c25351d780624834236809d0a8e475c101551783a6075c6c691d31b9d3676341859d0b3e3672a87c0fd1b5946fe2ce859f0d06133c8df950f094d46fe2ce859b0dbe133c2bb4dc1813a00826cec4c9094d21163368dac806f16742cf84d30d0600dc42244018dbe15da01bd20b094d000e20080031bd2113c2268d812772386a001c0031b3a00dc2f093c11ac24a8c6c08dc12a2d00de0018d9d006e3584a0a8e0f237e46c46e08d80a37f46fc20055179c1e50562cf859b030a132c29994bb0ff31fbc3fc51bf8b7e179c70d845508a210ec6c08e15279a37f26e0c40108aa10f42298e1b1bfa385431a84ed2a6200541fe4037a73600dc70c84010b3616fc2f38e1b08aa114421d86691b0238546fe809d241a4c542c2857d018e5b4c66247ed8ffe1f22200d5171bd210046b08539806e46fa200c5a10b3614e42008dcd000636740c187ed0e8636ec080826100e912be04b809d08e110062578d61080238646e094152dde2aba20ec5a10b3a18bc20e54f9830a14ca6e0c4011b823862a0ac253282a099c6d154158fda1d0c0018d9d095e35843f5c02700964f72200c0031b3a12bc6b080270b42166c200825304de36ec6d181010096123403887430fd910062578d610b42166c20087c70fce14e6a0a848c8803545c6f485e1095e35840018d9d0b42167c2cd84010cce122c3f487ff0a725b843118da30bfe47dc6f845398b3e166c35e81850a71100620086210bfe37c2257d5171bd200dc25791b91c3112bea9187e30e4e12bc3f588312a2e37a401b80d91c3619a42e894f90c1a094c04154f98bf253e46d153cf8b42167c9e755238b42166c24680f11b82548c70c5517800636742d0859f0b3613843da87bd0f721ffc3f28533091a061c0c280f11b9a545c6b044018b42167c200840323ee17c40268da30c4209c46b0441f8122107aafec1af0af152ee2ce859f025a12a2998c7c3100d37062d0859b091619bc6dd468783f21452001cdc1000637a470d86870082166c8db85e11c3219a4953cc930e3e32428e1c04d080537060018de90bce0fe2343cdc11b02000c6f48687000653646f44dc1800637a422a84531c3652ec70a46879c2a1144a768e1a895f) (ReplayFast.packedGroup 6 0x7bc0f485530b02305c08d85cb196230fc3538a46982f290c61d8c971342217464546a7874a1a9a5f4c00303721c5438d84770d52123435787230e3e000c2ef87870d2657dc08d87e90a86471c2e58c05068230fa5a1d1d52cfe471a385c21f07ad1aa62ce859b197a000c2f686a88d93000c347870b03d219a433686c88d53000c0dc87150d521af435846a9ae0a167438d8cc08d4b08842d641b983721a9468046a7ac961ba2352c6a50e461c5438f871b0372000c34484770a2e471c0fc82010b5a11c4b8585c90006167423b84f906ce25946479207241a3bdc6e546a58b3606e42ce8cbc88df597428b41b980061a242cf859b03724e242a691a703ee07f423786a50d4e145c68d8a6f0ae2382426584c71b2e0fec6f046a78d4a000c34481b90a9a07f42cf859b0a2e33a2352c47700061a240dc84738a9a07dc2d6446f88ee16b400186a90d16167c2cd965b1a6233a45378be9186215d41d58dbf1baa0bb41dc8c1707aa0cba0dcc0030b92166c2a986f108de15f427e85850d4e06e49928c9106e3000c378859b08e60dc466444738b36329a1b8c0030d1e166c31e92070e4225946218a4d06e22f320dcc70903de07a42cf859b1a6233a45378be91a5e0eac93d88630eca06e40598b4288df000c37884730d4a343438c86b288db11bc23684709a1b167c2cd8d2d1a62346c34485c10b9233a4a3386550c82146c2a846a580061bc438d86b28a3710ac70683fb0996366a239c0030de2154c34485c10b8e1c240f4847708e611b423886930a361c6c38f87230b024f0c30e85cb191632b45238cb1187e0f041d28e170cde4b7a2e5c0030d2610acb5183c12c39146e00186930de2172c2e485c70b361acc38c86a5195633146648d0d192111ce28d8472994f329c9c7ca4d179a05344d5532d8b9a109c2a752dd8a5a26da953c689234d4a263598002a2eb046c686c6410855329e0018d9b08aa11346b191751b192a3e0d1837e921b383426a8de6837b0d2c0de485d874a21723d9c44f1afd1b261e987b30d91242664888f3090e331247fc11b19211fa63f48de1089a384a42ec573265a21723f4c44b08a2379a349c5eb07e914161f285e5251110ae6f384c709b238342a18e12878311343348de48237000c2f285eb023637ec21b8de6823710ec2268dda800711dc215811b0d2612341e087150e36000c2d094e5193112362be876303f216b21e0c693023610ac24683c107f20fd42be84b10a090f06349811b08560f042be95be878311dc24686930916046c38f871b0c3a0f02245c40b07c50f06246811b0e3e10ac38a87e9278611dc00183c10d261c6c2458e17111f32c4a2b8c8a8fd311dc001848d078210ac349811b0e361c7c245938f08de15f420583f50c3a5bbc645448b898a122c237840b07ea1874b7f4693823610ac24680030b42167c23b86930e361c7c38a8d0d1a6e34cc67684870c82242c11092470b5a150c9e1857d29d23832349c003111e1a4c08d842b091a16842cf871f0e2a343c67787e9248e122e547848a911f11dc08d842b0b42167c4478cff0afa16b438f82211a1623fc2438cd2911f046c215848d0b3e11dc653857d0e2a549c2d693350e3e08849e18c8d0b3e223c2438cb6911f167c4868909111e19042ba8e12994f167c65347e98d7a1a4c3f484871a69382e2718d98951f13141fe804109b64a9c2a184e3099236523f1c19d004112e626d92a68917137c26d84c91bc2150c6ef440d802a537208dc5a10b36046c64f43e78972592208dc42b091a000c2cd847702360f9c3fc84b1097232ac1f1840b0b9a109c23880e311e610346628487192110362cd87130e3233243498cc687c711cc10085188237167c2cd8cb5085611dc28b820108e210a40b98513081a0f8c1e0848d00061f8c705848b2a461fd43de811b0782000c6f285db07e2008c01047e388ee144c28b820108e2102c8e3848d0006166c4d58c0719221f8c30e8cc50e221b4438e929319924f0c19f97068fc71c64389968a8237166c64889ab07ea0fe48d8939b0d76046c52688f3015e358c0c28d468fa3109c2e6446d83fe11b42a8442b8b3a166c2158cbc89670864915442b9a021c5425983c1091a000c23b842b098a2a3c38d87d10816122c38f861c88571c5423b87230966000c38485a10b3a07a428b81f90b5a1c6c2a9871f0fc6162c2158c5d14c6271c6898d151a2233541ac83a50c8223c696e83ce885711dc25985170e3e1c6c10094110a261c541e0848d00061674205847111e2187470595230fea1ef49e18e172e1210ac32f80232e1a46c49cd96c0ae1b0f0491d8de4ae1348345c747e38b3a1f8a680c59d0b3e32ca547c71b0e2a14645478d00ae0f19046e544b3ae125c14b8383e7078212342d0859d0b3e11dc38d871f0e2a23c46598c9d197e330c64784b3248e11cc320840b0c3a173431a8e16ae135c14001859d2e115c2e2ce8ca9198214b44d448f1997e23c464757098e361c543f157078e3e5c1a680c5a10b3a1f4468057078b421674b838c9d191e038c478c48711e15c1e2ce8cbeae0b16742cd8cbcae074e6c08e56ff89be3792245c4c50915146e100851aadeb068c2a856ef9bf210dc6f247d18b4216743e84df59ea637d2a72cca30d2632929f1c0e308e54cc602083fc9b3b4f8c201482f8bb65bba3fcc59f0b36)))) (q (q (q (ReplayFast.packedGroup 6 0x42cca368591201a18c4689867d0de2126485f846108d2175c85885fd009e204485b944d0b8e170430e4811a1620f6c34188110a1e1f142044d1388ba116c9f990b9094e1c442c8482788b64fcc85d826b0c02116c22a93f3216a178c33e8620894f116c22a93f3216a117485c84492166131427e84f1217e42dc2eb86831a2639f43d990b10a1e40ec2538d1d1fad129e2fe83df0892116c9f990b3094e1184327882720193476019805504e2020a253c44908b64fcc85985fd009e10243e687c90f061fd467684a7201a345629e946c9a27116c9f9845d217213c485b84fd217e1a0c2628455216a11248598d1321624f4423485ff201a51fcb73840f00363f5c286842f0a7a129c3fb903b0f0633b2689c45d08b64fcc85c84f10bc642dc287804d245e094c13a826b207642947eb80f9031259e48fb4d11a8a611a48db8013002a4fac20947d1855a1f42255c469082500461ef804d0a1e00443fb84aa9a1f01342878d9d0951343623084049a171a24684c5430981340611f82ba99ff05bca079614855f472c157442b8b7e10aa358d25b0d6133b6156953699b71394a224cd9855a5352653c54327310bb617690a298bb13140b38f4c98b7170432a4c4f81664c220eec6450ce5042610c81dc8207040c0f381089897312c4f389bb08f62722625d4b5296515860c7856126111e7e220879e98631c8c97a4c17adce4cf25f4d25503c52cd60258a638baa50620f4c39303d12986145809f813e59ba26bc4d72ab11f7653087dd137d29861a6835912d5291e22984511e2d242e31a84329203186c33f485da63e02da364c44d0d9111bea93890103a608742378a4710b90e364858b33071a2bea485c3a3071230ba384c7092779240638a821d0e361c7ca93858b10ba123c98a941114c21acc32d8723023e03844858cf71201298608580c1038e47d497f4a4783865974a088517040604e49c349c58bb217542ed916a936f19143238d2693674dbc5a986471a89187e2e285bf0c3d242e5c79311085d24262e285bf0c39240661d8c8b260e5a4247fd1c7234911be0618b8f091e549c2c580c310ba23fc00b95510b8e130423748ffacba146242ec71b2a4e162c65c47f9a67a5794aa247e982e2580419747e3a5ce07623e8d45d04711ece234957c8f3303e405c4793805606b405e4787a3a251c2384c3c72b4d1b261f48859089e112c79446ada05600cc0b446a99f521384265913c8d4f18c432845cbadba3adc0d88edc8aff2954672856d19bd153e1f59295285109762fc831f04ba183c41491b30f1a08ec00682ee89f308940478724891b178c97844738cf2196a236c0f908c9109e2418b3487cf4c8442143cf8a1e4ea21b8c4830b4d0c8616d8643266e05720f7c683095906760ce814483d30cec17686d70d2a1e4c3cc87a10641046e0cc821d0b020772001c46d000611dc08d81e903de1c542f585ad03ee1c6c2a6868909e61aba0f7c11b000611b40f4857d0d2507a608d800303d206e627c8692823706e42d0859d023632720f4c5a10372167423b846d0e463174001868f0e1207a42d695270442271c531871b0e3e1c544808d131a2234541728359074a0f9c1e9411b88da1c8c0dc80030d1e1c242d081ef03d21c541b885e508e6109c0fb811b0a9a1fa41e784b10b95046e23681b900061a3c38485a103de07a408d442788e6000c1b8847708da1c5439181b90d1e1c242d081ef03d216b408dc57d0b96000c2f285bf0372046c908842688e711dc236848f03721684522437188ee11b424781b9000616841b885c70afe291423687150e4606e4001868f0e1216840f781e9079e12c464c8ca5187a21744d143cf88da1c5439181b900061a3c38485a103d2167c62d8d0f138a0e94684871f06b20f3c68543e78d9252c21b8c47708da123c38a87230372000c38485a103de07a42cf83710d120f9c62d8a61091a15f4239448d9a1e33fc34786a687cf06e41f3437188ee167c2d08003037211b42bf848d03ee1c542a7857d09620dc43f48cd28a9f000c2a7846c8d4f21744e245cb989633644d9885d19a115fe24681f70a3615342be854f8e361aba28dc57f0a9912362d6871b0de215f43574427884e1ecc6f341a183421f8a245c0311b8111b62cd85a10372327a215c5c90d6d109e22a844d1ae10f06b64857886e314142a741b9800611dc0dc85e50bbe19fc0dc80030bbe17942f585bf0a361234354859b198a109c64887e90782150c21591c719561ab435d84fd06e1109e0dc848d0b3623fa0dcc51b282211dc24686a90372166c245846d0b9a109c23880e3121111b623b851b28221aa424581b90006172c25887d108d9172e38c87130d5d146e3fc848d8d521c8c38a871f0b3e123428d85cb19d6313c67786a70afa4b7466d46a780061a3c38481e90b3e11dca9389b714ae0d641d283cf8d9252c41e745cb8d521c5438f800308ee172c2be93350b5a109c0fb92070a9a13cc3f445cb8e2a1c6c944451b891a1aa438a871f0e3606e4001859f08ee34cc69b8ced090e19044858221248e16b42a1857d2812146c68e448d8d521c5438f871b0372000c23b848d0d5e1a4c3c385cb195e332c64a9175199d172e00181b90e2a1c6c23b86a9091a1abc38f87870d261c8c347870903de07a45f485cb2a4e1fa460b45cb8006177c3c3868f0e12) (ReplayFast.packedGroup 6 0x38160018e049be7000c6f94dff800637fa703c0031c0d4a3e00c928e9d2b0fa474a41bd841e06f2541c2051505204e1d68812870f0cfc9c842ed870e0cdc1764dd38006374a9dfd03d06de400a9dec38307694e6624193978ad6498286dc6430dcd062e106806b0315132e86d84c709963d9a86dcf6f09c2436a9b7c21d0b16076a99ed0a32ae54cde17a838299af33d466b847f1a314cd633094a2a643038c9df52cd83a60274966478b85321e2a324c5b50c91172e01785ca9153122424188a8a50b00bc09685cba9520fc2166c5cb25090b1e16382cca5bb3b84836845b210544c62b1885aa10300a496e4f2da32a3be2791d0990f3e4202627d2790e16031a2afc18f0abe0e846274f199e5a3c8c89884491e3128e651c9115221210fc89047298e5201ca40ac47910294ac62c78508a1e70e9cb0847a7869e0d6c5e8441b81c234020f6c7e10f4e11ec20d81ed25613f5e7eb84df098e43ca98fc4990946497607184748f23198c91246e98daa1ba2178c36f05e21e4492e5315832e0dea8f8c1d723e14c4631784410c994c26135824ea60f1764ad752ddaaea01ca94bc5fd252d20562ab819088bf02cc22f45c3875e460a00cc5c300311f6e3ed88150b4d4b560768474a18b3ebc862830b22d14a86241864124494a7633f92898e3e126a16fc8a705be2c1293dc50b25e9496eade8bd095c72b8c2cc48038732200a8edc46928e1206e24a867e8ab7082c2ad881aa3974b542ca51a580ae00d404140db8422036a2d6c56d2c99119e11085530b59036e06d866508cd03beae080ee8d6f179434486b6a2eb173431b82b8a2df29ac492815312e545ae97382190406047c06091a8a23718dc935510b83a6549a85ad339216943b6b1a8b2ca17316fca0150b7ac56050c8e350b58c9e0ada859c1730a2d42c65948b2d0a56250a7d9c1fb0571234e5f7848511a519be858866f1f6542c689a866d228d320e110811e9223320c48890ed2b0d42968528f7909be3e22852c4e109c6442a851d3390c9d34d669a8d410a4a27ba806d1812235402ea56959a9faf436c26490e29f1f3e5426d8f8e9f530dfc1454f5f87d617e4a45428185320a0277bc44f005a0fba775ced30da50a0615686312a2a002c1404e7d84e64e5a5b8c44d16e1375615191da96e310ec89648e78b321654460c5430a0d213610082ba858f213446082c9058e239a460c8c105be2dc26e0d52d019136fe01783ee9b3b038c06e84309a6f17542fc954a9a6751e433f4d2faa5a0332141c36f28860a0a689c6fb2785342e37d920691ff423426f906e80ff00d403f486981c61254238425d8d0a0c1412e4827a53a055a408c3851d9e21a48b7478994fe229c03589408e5b150cb3f460ba1423bac14f900a894f17e4a4342e980960ba2236c8ff25210ba612d93d2846f58b44534055a7e6116c22490b3046e029c806805505d239f42368fd70096129a29ec4ef1a150ba69f9845b089242cc11b80a7201a0a7c02a95b723a2094c078903b0cd609a47eb8ced055a1df43c482e8894f129c81d42e7a502183a11bd3f308b611b47eb805508aa42d422490b3207608dc73e804b0686129c85893d1201908de9f9845b207611b47eb84492166015422a90b50a7a09cc8528237201a18e4327846b0e5908de12c866b054a17e42e88ced055a1df48dd872b0f1208dc305834105cd14f602a846d006a020c9f9845b20763f5c22490b3008a0144253900d0c721cb2253c25919da0ab43be91bb2a2911b602a844908b64fcc8598455216a299c858903b068639f41f2c269006a53421a1c02508d901569f9845b089242cc22a90b50a7a3f5c22e90b92176129c408860104d6015400d80a70572093202ac45b27e642ec253853d1fae11248598455216a09ac22e90b9102202ac1f2805500ba209c08c821f1a261b44852832f0685344eb1c8625092a10c21f2c45b27e642ec253853d1fae11248598455216a09ac22e90b910221804055824d049e240c2a3882707ca178c368897887cb0f946898117040600d48d44d13ab1e0cba533c4692dcd240ea369323085d209e22d93f308ba42e422a90b5217616a433e84a290233d7c100805908d63474a3f8543216242dc408849b0afa160428a850f0996299c05789029023016430080e104d6093229ed3f308b6129c7af802b08aa42d422e90b9089242cc111853d014211ac68e84310c9e150c2e2900d2dbe42dc02d808f07be42c402787310f02204229ec45b27e608cc29e900d089242cc31c80a70e5b0aec147453d88b611549f990b5217619f422d93f30a7a42c485d903b19da0ab43be91bb2906094c12a86250da2429229ec22327e6116c2538f5f005642ec22a90b508ba42e422490b327a211a42ff840f28fe403428680450036017c047842f0a7a150c2a396df216e080c1ef85ab0e621cb468987810fea1b2c67692a10951129e22d93f32176209c2534d1d814211ac21744a7894e117422d93f3217211542d490b4902333b481d44a7a7e6116c7eb8455216a117485c84492166204429e8543216e129c36590bf0d06132468e8719093134762308469216217f4027850f28fa1022253c4a725e9344e22d845527e642d422490b30c9e126424d900d0cce03c414f903b055a33b43be878905d2094c98148118446129c22d845527e642d422e90b90892)) (q (ReplayFast.packedGroup 6 0x522a7ddcfbb05323fa2b90cec9054a3fa2b8fc09b1f515c767dd82971d915c6e73182971c4d5c6615182a11d82060c718571781fa03e474557158bd24e32127c5bd049d5c4e38e8878ae230a9407c8e90ac3f1c644b254d185fe3fd2809d4d102023c1a778cef105460a8477e4f0d9e1a3c22768d013052a0a847685021853240742209020919357d443d82db05ba235419c88c890f721ec16d961e90f721ec16e899a91130b741628889075a2312778cef1054a434ab87d567054a55ba90dd4d103063aea809cef1052e404a218c09d086203342e2921b2e19443e1ac967a8b2715442c95101a202443c88155e1abc23e1ab86c20323525ba2b85c03b01c2487c2de85bf2a5a49ac06682912e1601748c2511b8bd2446a611cc2303063e8244dd3b902390b5616a889aae17093c97391a904055c260708241047e026c06692e725fe080c959964908ea0dfc93e483d84e220f2b34d7092cd228d2b84c3a30742294ab83c71724655c0e0e781c704054c1607080c3032e5b6c8c2930522ee197cb2455b789c20614a9a85cb0f820034adb5229830a1ed49148074adff293c1d08c44adeb23e416e8cccaddf168c2984d0d9a1a193a74bd48b05ba3a5aa26c2d5289a2a9216ac2d305aa2382887d101221d226e55282d911355bb64ee86c12c6b58d43dc5117995a0b6c61f510fa22e10fc88756dfadbe1282329c65307ad3fae36084df1fd62772b72d17d2dbf1c8c919511ba2361962aa5c5d52a955ab647b852f10f9522e02585f904c600a42ea96ac9def1754a458ef6adbb0c9c17e56adabaa1834161958cad471c5c32d5693809617e4a12568b98760b045bb4f058bba51ca231cf051e06118c7834f0d8d863c325b5c71d276922f65b582d9117943c68788c46acf35704064566fa4f2032ab36c13700412f065e093faaca708640cb81daac9b594c573564b83421532b24c13b02f51fb63f68530903b1ffc298453f803e4cea0f7c5d70c5e0f7429f8683103a16ec3e987f503dd58e65e78bc708fe2f320cfc19f03360082af0c18304c25782b1ac72b0c21454e21f844b09ca454a9b1c4f30d25303619f835918194ba6a8d9362887b3b7c837843d20d9179e2f3867f25464f0408e45e7a9da179cb815151a2a25a4c841843720ed1f7e3ef92e8aa7b54f41be433186be54bc9298330ac5b08648c249d78a4614bc4eb5623850e0ae2b08c37522e14a462349290abdb050c3469458884700a42278422aa0f01341329506a35f174c8d755078306009c039442788f6109a94fc5db253d3e961859506903313ac40c924d2a653e367d295ed1f5613947c655ed899a133c7ca4fa59f4a3ec2abcd5792bcf57b4af349958a9a10ba482c11523fd1abe33e89050d5d14764cc851d132958060df91c4ab7f017c2094005801e001405c54d19d9209a47134a318d8a479a41ec03129a1156e41e8a30831f063c2ad55b9830a3ce24d3d6ad0a3a14ac4d34c41988214944c64f398bb63ce2499c5db126556de3a191748fa30f7411180950fa156cea7885bf24a556be335878aa87f0964a1f55a7ab664a5aa40c26f290150fea1f8344a98b531417e4887a45245d2440c8831102148c4434895853e225279cc30b1e71566e2f1826b245d561e03580baa61318049844bfb86722feaabac6010c4132ee6648cbb1361209e0178826aab300bc0ad924d07d9108e07d83e683df108c00781eeaa4f1a842dc92388eaf0c2c3ab55218baa00bc1f94cbb8a4a32ea5a5d2d32a7515562b285551695543e16796ba9377083c4dd4c5198a2156462c49b9938215644dc54e98a462f42a72c5c90b821962509c2cf142550d60099434a9bb15a442d489988f6226203ec01500f9315e5988c5705b633e2a5ac56909014f762f193dc85071a142eb86e10c621a8442587d70f1a0a0aa59c5ef25e13fae3de87b9103e1cac7f541a38346523c1bf80a723f65bd2a58c45d20ed52a62b49260a75746cc3959461063a4eaaa51c6411a2d521e35391bd27914b6e258851480bf017ca905213815e484a373c695069a1b9c96d83cca8fb0b6cb5d43718ad20dc2a2ed2e703b5029e0538639051d515e33082db0c8a5aea075c0eb00412b362418acca8a7030caaa544d878e2a2c16c80e11135510e37f86892b720dfaa14c4b10ec6160cb2c53dd84ea48ba954d2110b7e4aa490e809d007a54e4064921b0b0a042427a91a682b300040068158895b04b42564099813259b20f6c55d0cc207b2950c7130c39184e2b492a08083010409c84f502d1184630985af0c2145d601393dc8f9717f402782ad08121f2ca414019803245d28b5c01922d54cee00c933a89170064245532d80324cb20d0c01903411f8e00c87e2a8430064a1052ff80324bfa973c01925cd4b5e00c92d69fbb00647ee530180324c02031c01900c54e1e00c9386a3ff00648ff530580324c1290cc019243146a600c91a88cbf006432f46b980321ae2010c0190041173600c85cc918f588c46354118c9e240eb72890292df25bc5e8540f805a0fc422c885ca8075bb4a3f53d3805a0fb28f8c03123e115861d285608d9311dc36453918886543a969c25b25a54cde0cd933699b7176c66d4d938006364a6d8c0031b6137760018ddc9aaf000c6ab4e038006380a700c0031c0136f60018dbc9b8f000c6e34da78006369a6bbc0031aed) (ReplayFast.packedGroup 6 0x75c0e8928d04ce0904010813d0a12583488b8e3f9f1a38fc0c184d6897f04f425f4e879df626bc606cc0d054a3a1a606d2691c490d1e60683469d2f3aa47cd4c679d7a3b042208ebe97ef3ae41528f74868f0d1c5fb4c1398ce274419f8c129d173a2c27384e921c53a2e86e84eb21f134ce2728f7085430a8401149759a6625d40c282971c49399e77982972029388680b82971df1370627084e309ba4512699ceb9052e3d02620c267056d30b62f49472921f135c61686c317fd22064c182dd121e2202231c4631812053452782dd1115302643e82dd135923761d7871711ad206e40d84630d2a5bd246bc81b11ae118cb7a81e918560b7446e48db91b621da5fec56921892f2e50f8bd3179e2f2c5e34b6b8b7e542a545c52f17c529ae27584e92285235e60482dd11ad05ee00f817a91ab235416e8bfc91b70b744b94891a3c6142a40dc8f705ba332a32bcc411885118e5e782dd11950a8e535916f13490a8637b865a80470a8401182a305a71c8454542a385460a86011816d00460a8423182bb251a1c84a2642a18cae0a84011916308c61c84448902705aa206c327970f155e0b4c61d48918046118c150867f007654b406481152e15195e15086572672118c33f928d2511195e01191df08c61c4c3908656911300ec6e0465780460b54b3480e12a8e0864b85446388c6008cad5925523be078a231c0232bbd0b6e2f4865c8547008caf142a180464ae214ac2632a95008e14a80231122409c05393f305425c3c4448891052a409c01182db0bc608c400a828f0b8a09d4ae5861d0e164082150c891052a0b6c2f182751de24bc491682a305425c64760830d12d10b6e0118891052a409c05393f305b600d413982310cae16fcb87828f2d161c2c8e842db8046224414a9027014e4fcc16d82670cae5c3c23188898e425a2a231c29511220b6c13386571dae008c81380a727e65c3c7808ef12b961c8c93c871707ae1c2c0fd871d118e118c250847527b64acc8ea94992ce2271478682a52e22578232bc0232026572c93c87170e16222216dc29511224fcc76a4295852a17a411880350046224416d86790e42047445e42dbab961c5c5b54295804617a4118801526b200d444893f304a60a54b84971b204a3a5cb8e82db0cce1c8445e80f1023a1254957972285b70a5444880230bd208c400a935927e65c2481280352e363a5cb8e8267002e004cae5871707ae195ca0681f703f20e042e494d0852b008c2f48231002a4d6401a949511224fcc14a82a11c423ad476282671da20c340c189688047224412982ab1cce236c16d85e3245a09ac13a823125e23b5c99c97211de2004c011947f00963c0ca4187770e824ff403897111d750b6e44888db05b61c643908d331de24c9c4b24d3385b6236c38f867f04ce194e99c928d09350b6e69982db04d2194a16dc8db112234cc778827b047e0b6cb89923285b7078c81a82db2be934ce733889127e6099c13993391d16038444948db91b619dc76648db912217a411880351f6609ec76690290e42199c11f82330046525473393f304a634cc9918ed12e124094b8d96e70baa407c46d960b0d7a03e490d92829a6717a476686370cf634ca766cecd1f6717a41338fbb04ce4ce413a85e9046200d473393f3251a3a2eb6f96e51fc644648818e971d15399e8098e670ca6399c4488fb31de20f2411f90350e165c4a81acbb517eb2fd419c898c8ca7194c9469232a05319ec08e4fb39f66404e390871328093ece7338ecd9d9a1c5c7d94ecda23648ca733c89127e609d413382731d9a099c2f48e671f770adc31b94789ccf4fcc448827504ce09cc94692331d8a1c5cb8a4891a4a64ee4a5685bf0bc6404ca788e672cc23eec81090351122434446186c3224a0a6481450d19cce3eecb375035852a0a8c81a9032a0431c6438e88ba9f77399c92985bf202653c42f193b927e6094c078870b2b96199c40d96d30e265a2c908952f280a4084b73889129165c5c957910c9ccf494c2df901329e2178c9dc93f304ce09cc733889129163eec74b9716a02700eca9680c924a654b42df93b900764a3493580e10466099c11f82412a1600840cd941d20264d84a2781152432460cb248202a027494c38585e3295a4ee4369901321a643443358c451812332c1c389aca83b4a34133870b280a1c4c92985bf24d6542c01d952d251a0904010819b04ce1c2c11f826901c2178c9dc940506fe04dc09d8711283a080c80996ff022a3a12781d10d054a3c0a780d109054a3c025b5d40d16d55c9e35c938701515c96016954aae475b9c80f57099e020a5c80e50259e120a5c812501f9e060a5c80f4fdd9fba0e02957c0290baa582a231c269046611c480696e711ea5c442315013a55e0b6c809541d84824b9c159956d04320424b8485a92b75236e46d82d9202750744c648ed816602c44454463a026118c4764fb387ae5c547d9425d8d86174c12e52d1aabe555276acecd1dae5c8476a82a522463a5c8844fbf8b7e1724489d2d104612246812829922452226444889105862e6c1d68a18912322441d689129ccf0a541518fbf2066399c74b902eae2f3a4414c8e62a917407414c91089daf3a441528e269dab3c2474b8f009d8b0a541508ec51dae388474b8ed49e0f5c5c7834ecd85460a847188f2b1d9a3c5c74bce97058a))) (q (q (ReplayFast.packedGroup 6 0x32041608b9681b7120415f8c3b1e320b0c34a8c5f16e6036c4ce42c397722d6406d8966857f2dd44cf8c6101b63162150c21b053219fc14b8219050e008c06080c3038a2a0c9299255235216f4b7487190e42598a14cc21b277240a214bc02304360a3639087130779086e143802318460cc414683af0e2e196c14b871d043655ec45a82bf118e0d7c34a828b10ea0d4c14c93b712e90a5e611828d0e2e008c1d78287043622d416b82bf0e3a231c0f4829711be0b0c5b4429785ba0b1445c421b98460a34198821b2b1e557ca898a9102390a36611871718460a84143828d0662008c32d83bb052e55ec1af88b50ed621d4487835317ed0a5e38e88c6851b308c38b82872bc6008c1dd865b18460a8438e83312abe087cac79513023a11dc08c828706be09ec3918961048a08a4197967106ea0bdc2e6863b08320a34ae4829708be1f6c36e8d451a7e0b5453a47db924a27bc4f387df1395117e679969912250a5e5138bf317c21f7c5f7428d8cb6008c1dd83312b1e308c150835f065e0dd438e821f02322584114827b048a0bdc2e6863b08320a5cb38811d0e4611dc1438385058a245c335828d08be1b745ce8b9505aa286a36ec3531df5117e5c38b85170258a450a428d96ca27f45ae8b611422204c36e820b0fb6117a145c28b051a231600a88b78b7e08c216bc8b711ad0a8614382a12c42573215fd5d705ba0b1446242a18662308c1438023023a11dc4ab87230e3a1c5c1dd82a113ea0b5c15f895f17262e6c50c8b992c7e2d8a150c21f0232557c13d82a12dd1257e55c82bf1705255e7628c2292272e141628cf891b34bc40e089b090eb257c16e82c510e922d645a95ce8ed71dac46c490f807e4bc4a4c81630b7e007c09a828f07052366ae7895f029a576246bc8d905862d9a3b5c2dd058a2e9a150c2a10b7a171c4898382852f0a5cb328f2a852f0a5c15290328663308c46b83310e4600ec38e80cb0192086cae0817911010cc646b8c23050e008c10f871d007652b4a75925524a64ee4ad6835f066209142df87230e2e090ca78876b075e03040eb81d123525c345418ff51b3a45c42848957150e26944f389bd121e27b2543c5091c7e347c69249578a120a1c1628bfb0cde25644ab915311911daead680cd077657043b5838293eb27d454349618e2e0cbc1dd82f5270d245e162895712c625744b08951122e1914b1448d798461c5c0118a8d1846032c1d7871d11ad2a463918498951b008c01d95ad1846495410f828724a616f4b7483d504f527f65b08b5d12a24b845b249f593ea27f455e8abf1576554cb1449f5858a2a444fa8a8d2c4e2a4a543ca87058a2a6a62bc01300364c2c1184c418432076a611c2872b952fee6118e8497d316fc8db4a8b932a2142487c563121d0a860fd82a095070454086820285431a5c2e296e8850f0a1c8ef82a0936316f4adf42a185420a1c39095ab050e2fa4150c287054226c438c8a83234a1c7cb434a83a50e00d4ae982bb251a07ec04042a185422a0c4d8871300460384aa383bc95070a1c92a49b1850e577a127c22b045a004c12748e384660e1a46ed44f23e50b560598a8285430b54143c2a10e420a1a40dc701103523562738f8c91933e342758bfe903707ec0ff94ae850f0a84143871f0e3249ac40d453f977a2fec4cc451d9992147466745218ada288228ec52f13610a1e14382a1006a09a499c928d046217a494e44638b920a42159c2b318c6319429289a485671474295852118d90a1e150872105421c4c15087190542008c29f867f0e3e0ef41db8375050e118c13d82b310362136b75954700764e0240dc81b05b259d240dd6ad11e514fe2f4947488c7099c426836687632a2c5e842a180460ec4231926b05424ccc38e88dc8533406c14c90fe85430ec429f846324d60a8440d932905722354471887b119225d2471d3f3004600fc9db942103aa4a3c47188c90272399c8c48e2091ab235460cd4ad0da523569b2891105722354072934d1d524edc4ba887a90370ec41339573246514fe13482b688c70ec415084632666310438e926b00460ae40ff80e52de21c5c1dd83832ce2206a231c3b10542008c1da8463265249ac15c936503fe03941c196f10a7e1b4c754453fa4c65312231cc410763008c62b83b1075e118c01a82690a7d118e62b802307620ebc5b581e30e3a1c5c99988d687633b341d8827b1d6a0384074807e8763315c7669333054209a4768808707624edcb8984628763315c9998ecd04d23b4404382a10762118c369887888c7118c5fb43b198ae4ccc76682691da2021c150802325e216fc933801f05220ec4369881b90f2206c60c4ed183c600ec6974ecd98ae3b161ea80229d7f03e403a4e438312061c7214e1da4d2061c70e4ebd8076558a754c9111df6235619d834d11a914fe11885bf0a7e0a42743ce8718312136426833298af315c9194e8797ee0c2c85482a51dd9315e01180e11d6a3aa462b83b32a8e2dae5b5925298af3aa40708eb50542008c62b803f00763af413d823f0e2225943798e869d7b038413382ba98af008c1da82871d52038475a93f3054208c42f6928d04ce08fc12080211a5e315c36989651d0d315e0b381390da614044b285831df651b48c78c569d5303847548eb584d20aea754c0e100460ef410c83b7050e4fccaa3803b295a) (ReplayFast.packedGroup 6 0x163c285404fa0260a640278901054b1de444d404f809e008c14c861b20ce03c43338253092a4fcc82d85d5054a4174b738fc505aa39b4014969285ab12548f094c0854b008c83380f104a64abc1988e6c85330a9414c811d247a0a64152811d086e185416a4299886e013c01182a50e42199c129807b04e609a491685e720ce3f142fc906120b60a6477b954525ae3b742579490886f013c01182a501e2199c129905d086e39b408e860b20ce19fc95794ed20b5182e027802304a6185c33b9061009a03c483496b32362416a21bc04f00460a94390866704a609cc134922d1f8a179c833905b0532175418e941f0ee24a5a152c04f0e42199c01184950cfa419c152867b20d10a969f9905b0baa03c4129843720ba5b9c7e285f9054a39b4014804b28490a96b7393f320b609cc0899491208e55141524437a7e6416c0788253255e39b41398113208e3b7422d95f6854b3b7422d82a485332594823429787360e9c1d48a40809f1c6414c8761247a013c14c8115092e125401d95ad15061c4c30592530b7a1704adf829706be1f7c21b429786ce05c414b460b8ec21c4c14c860b092e125401d872104f65b9c1de87df81824e023b0c2990076185c11846b1991e2ddc6488c3b0db2309a30cd11114a1182e14c8113245a48f221bd44f29ce0eea14cc43720520a6221bc77905310ffe21e844f086e3b821bbd42300e90d1e2ea85d120ed0a661a3804f06ee0ffc1338721023a4fcc24b849508ee563c1b382990665171e9c395468533008c8e0838522b24bd4b43965b0532171c38992568b8f008c196850b0d82154c6239261198d0a6614c949887ff0d1c0278377023a125c24a8721028209ecb739688868f0ddc08e8497009e5b8c1358721068d0dde02795f1245a09a4390867f092e0d1e0a082c512c90cb6011860a8283008c06dcffd20ae0a7c76d404f81b64ee402740db809e008c06d811d092a125c2f493f30c9e51ec97687da81b71de4027c04f251a036c0a0809b01c21c7c196867f00762134066432d8542013a160d04b051b5624826414184e25b4a06dc04f01c2340494692872a8e0a32027c72101b619fc24b804f014e21a41b391592d0e05e48e396e72c220cca06dc141275a0ddc0278279014e21a433e965f0582036a0a0c04f04f219f408e404f809e19fc0a0809b29e24eb4b698115021a17141bb827b00765c320a0c04f0cfe125c05388690cce0504ac7827b2dce49ba0a0d3f3014e094c0118269298e0cb40a042a5a7da0a944be898e8283050476d8fc320923d248c79055005634da0a0d6d5068e4fb44df8cf52a8a05021a3d48d030e26ba196c117021e01ec078802325e240ac2e786b902d2471404484c5034a075497695f71db64124a079052854b0d1c9f4428782220ffa06dc71f0cfa597c937404f8c2e029c43480f104a6008c916826b24a6315c14593f32b1e51fc1ba832d12ca3f0c825904920ae463c735804f1765016e0c381891c69008e0118287054a56aa011c61901b609ac15b805b0046036c152828711761c742e3461980b6036c78282a581b619dc02dc0db02da1ac402d8287054a0d8c91942a5850e036c358861900b61d84978922d054a3022358c6b100b61c8c14392328d63036c13a86b085a70b4c5f746b18fbe016c14380db0bc648b413592f105760adc100887526661c5c16c93f310f20a1c01182a511b6220428b96111d0e1acc27786b090eb036c91685e325e2016c143887b054a1d8606d922d0ec11f7e06d922d01b609d402d828710ea1f7c06d85e311691f7e06d827501b61d8613582d9aa5e494a02dc0db245a1c7c02d426f8e2a0eda02dc72100b5086e3b089a880b7086c06d86150c360b6413782bb2672456402d967685b31f7c06d861705b222d697882a485b30a1c4c682d910f91f7e143888904350a961528c0c84371c8406d861b0e3e086c143c0db245a1f7c45c81e3116a0a1caef48b9917222d4143871d2b8522e645a80db050e189245ac0db0cfa1f7c06d8813a45a04723efc0db050e48823edd69d1921117e0e888dc87ff042c81586b8850f117c3918286854b38741528e42850f0a1c22f80db07fe48b43b5c21f2d191b766e08fb08c77597c15f45c7a76a1bdca0640998072026222fc45f0542036a22fc2872b950ffe06d82dd8bc6494a16ad22d262e597c974803b05aa5aba143c0db0c2e494c14342d5843251fc25780cc85834ba4a3f42a184d64a32143c287023a19f406d4287a45a036e06d91df05aa1c8415082d507fe1c8438f828705ba34841608b7e87ff036c198c07b04e63baa17bc4371e390b76143966a85ab0b54143871d2b950b5e06092fe85ab0a1c16a87232b950b56143951085a7279c0a68a70858b55148ac42c3a98217b436942bfab8203320cdc19b040604ec1c142998396236214bc3b724a654f42e096dc84370a6414b417b803605ea06dc21b0e42036a0dbc14d036d0a8614388bc8533230c297963081b70a1c06d88bc852f239416c88be81b7086c14382d304361c8414c821b0cfe0a8406d958f092e1c6493740dba7e60a84aaf821b05320a5cac7951b2a8e19fc24b847704324c841438023070a0ffcb7388d9082609ec62087190b8a171c19a85530df2495c6ce80db057e0b0c78c82c505822e5434a8b60858b2ef434a8c7e8587314c1608b80857f)) (q (ReplayFast.packedGroup 6 0x1be014806e92d300a40178e3688a7114c4de492fabde315240ec7bd0d822072351c9891a851a7681591728b671a8c2d9869c9253083c1e947f98a5e21ca3d3c64520ad114e32189c0869f0d44ad2835114fe0d4456c835108a6250438c834f163e154c590871d160a0b8442d848316290d463d3930f00460d444d7816d15350d4601187a706a208ac01f8b9e8f4f4c3c4944351925e1e9c4d7835112d1114e987845284931fe412495e502ee1462497c92f156d24a60b686d290b3038434b413f827e0e023c2c13b05fd0d265c283491251114e8b1822b02da00fc369927a872f114c1cb90d88dbb121c24188d087734e241dc46c98dba272a22ad3930f0a2f4a21cc8590d92291c8a184551e250bde17b843917fe2c6a0c8cc5f16e631e40c88c24981b3134672839f17a9054e0a98151123d302627084c71f01300ea36920e97ff116478d4ba7974e41520d0c1a10aa12fee830908d207a400c141908a97ef07340e2820297c32a6c5e84bdd8b7a4a6a5e0cf4b20d60c2c81c4b379ea20c4c846447988f22cda5dcc6ef0cb52e9e3349056974b3d2c82d906b103240e2464d02b02d113a60118b1889a323247c684e909a12e7638d87150d652e6e01188c695f346547968af9087e3bd254bcae5226e24e2497ca9706a624ba5ccc0232b492e5653f8b230c122c825c9cc671d2e112422d8f8a970f54c42e48d08970b2b5c49c835514f12e0e7ab909f061641025c0d199027704fc09d820296ff3d2482c830b206d2da65b48edf296241ca5b4cb6908ae11647744b69a132116c7724b67912a3ff21a4c34f069224fa1dcd1a707712af655e92dc8c3f1b4430f4b63acf658e41a58c4a918323042854b338a86145a597d4bf13492cae3188bc096373c442239128925356d4494442b8856481a466c137225512265ee88cd09122f6a581cb1b1282149c5914af9a32a3bca529c56b14a52b8628c964495ab11a49f59550957f07ec23a4abd957a4bdc77445c3951e1c5c2e18594957b11042248ede95774c8c93e92d495732cbc4548b2c82e7146428981730a792abeb4f8c90954f4df452646218bba18842e296d095375b5482a86c120b12a665578c950c12324a549c5bd23ad281e2e48c5a8ebf2ccc5968adb140e1d7c57d4a91a09a3b6c221904894032804574839915a924160868904951b11eca2b428386120a0a543c4d5250929f60e8900a94eb008c8e048bf804646b217bc47705ed0a5e14b88be903300bc40c4a7389de510a2afc0230abd1d5e2758756912b00b444a489f8046227a536c023247d29a601193ba81cb0394b114a418a8613b42df8433003e17042604a2786ea17042df96850521153e2ed854e87cf00a41f343c3878633fa190c3a30641224e02795ba8b5b013c449420b841616b250dc4c522dd248e12f95d48ae329cc5378527124510f62b3857114d10ffe1ff843d20fe110c771435786ae29f236ec4d90db9272e6e08f8e88a311444e546dd89be1b7250cc5070a1616142614a15a23a440c2758f7e836f2f1464b8c95148626846478205036d24c64988999177a0d3c5534a1186920d3c4cf493194220d2c1a48930942325c41aa8a98941f3204629856f18c927f68d4832e88730bdc8a68f25088644ca17bc43905ed23564c6814d1469134626888d5227d26064c08ee9246a3b8a4c0c98120de116c845498188aa113c83b497d92fa413a228c9810896114487045458b3216542a285069313149c6984815932e26244cc8953102a26424fac35318d1274e1a6834b13a527561a589ae930343bc86c845721d525f682b844d2091114e1cb897d08a63bca29fc53f13aa25c419b898093ab0cfc1a58ba492f72e8419b834b12f5273622090e4939743dc86e844d21d526c6a35883923b926764c796a68f17012c2fc878a931f393457c497d872e43720f4cbc5192a309c64b81e9180515c62b885751a4523c61cf88f092eb197c28b49618aca31624afc211131d255e4ab8e2b088238c24abc45b08863a92464cbff119244e47c645678b4629b42b34881943e2ed41d28bd28acf15fc2b2856714b90bde4408e6105ed24962b4856318d5245ea3f957d2591045e08b810f0405244eb178b48921f2c0c9d748bf917e594458940a5814a10ba480c0c101860082472d65f11b5013e38c804e91bf22d459d48db877a58b41db48d982ee0b5a46bc3bd208d231e58c9641163d230e4a78569128522fe1cf839d141d013e027835b8e3e56921abc35716220d544a6435786ae0d6c49f48bd95ca53a457048b9aca60eda45ad63d2c090cc64a18b2b0a4a2cb2027c331009e4ae244dc5d30ec122068998e611e2521ee0ef81e100664b9a42ec02d10ba4f4a43cc389074228ba434c0c1018621a243ad1010d6121a68d48021040604fc199484d939a273c2ac89d490230bf4a9f443988a610e42258f0e872f5b5c875844f1df10e0e1c183ba86630cc41cb867e8fbf40ac09e85068ee351bc671476184be5a4a33ec1d7249d185e1de90688c2b5aac557460b809a012c7f04011899200422f3c5e72add0cc638c83308bcf11248c64497982e58aa198c04f24aa0cc224ad0671cda097c7e243318662563c24a804f092e08b411585bd0026104c93744379db6415c1539046872f013c0b6438d9022008cb3e8ece8663013c8ef42d5871a30741cb8c588533) (q (ReplayFast.packedGroup 6 0x97c7e64e239c46097c7634beb97d614945f84ea5a0de13847a84e9989a641ba74bc03902d1389e7138f091d9239762ea8e5c98f731442ab8c7a9d1b3a3c12b8fe6944b15a42ba8a249d172edc2408bda943b28745e84565a11e134c84d45638ac62f8c5f8856f17b5158e2b18bd50aca2f7a2b1c5630ad22f9a215c6fb08551f9e3f38f78899f095c2674e87a5d250d20f7c44503dd39760148e5c850309641404d45a7aa35124d3c64f134d3a16027865885070a7414140118d060042434c21910d13a0e06093049ccf01ecb93478ba8064e92267c66b0f1507be26781ee8d5f177c3574e6183ee580272ec5f9287d0aa601182a88dcf0e7c373429580520a525aacb132afe2d5271ed0731eaa206481f4b89804638f48304ad18cc22e22168c02315a222cc1688b549c7b3b8c14d9002970b008c5c24a7b872229ea601d2e703bd28ae1d38a2d071e28aa0afc16102be0082573c0232b062b9a43cc8791e4122ae05788aa957318dcaa192e4857b300c15e4a95856e22ea454c8a9157127de0c381891c790e564fb8a79072a2a5209fc2fd027e0bea60fc023183d1b7685180a681431b74050890a915f161c26048a99cba22a424288ae9cbb22b42438b4c9c874efc83049e58aae279271fce431c7d0c0e18196829c9b411c82c8309206d390e7218f5b061a41aa721c30f06223d2a50eca1d06b2246271fd04720b20c4c7a44e3182760be23a9c207090e02bc3a9415d8e0e0572715c25f1e5d388613c91de9c3b005ca8c4dc18baa57ea356ccad0c1232ba0ecc6ad03b13516a19848a9a8709b48ef45ad81c24c8c2d640ed8a0234cc26140e99f5a03a407684109a7f3ab412b8ff6982f48c473740fd81fa305a699d5f90a152e7e5cf92bc9a4b14bc5284cff99fe3dfc88e830b2159318e12c82631cb92056631917b090e120c47943ab8756205250cc7df14312eb68b8850896bf25845514aaf898a059c8524a13a0e241e426790728b8f557c2e39554940f45e455784832d511416503940d0a0a11d209ad1f32d0204cc09a8a8287172eb45da838b143d254650982cf16be14ac4a84d219e863de47c28e392d6e3cca68fc2672445342601f931299ff33fc7b08313218533fe18383091f452cde59b906099eb33d492c908699eb5b1476f844b1dc5338ea1b9460998352649338133066531fe71a8e6f1cd2206473d4019803231e60ff81fb03b1171e0af81610b8d31b68328fe51d1a441481196b7223d31a694782b898cf30544954a5d984e05a48d48137066528be6228ccd074a293a40aca5d072628ba1d5c3ab072230ba0c8c85b032214bc40a40eb81ce03aa631d17f1925318636085b298bf30ec1ce8a428c0b102c3024c5b8cc6057262bd0c108863bba623c52b12d53056b158c15238d309e00a93b2984b4bf499f4c23803a518a4b0d48f2cfe0df22bfc56312c110f621e857e982b59fca47917097f302bc08148d397be28841cc8bae8fcf3aec2218f7c8dbb18d43f3448989121b744694af58886116c8ad4771839259e2077c1cf038e03ba326c7710c9924ee49d833906a62bd254fd2491d3a11747144341a2ca2a7c7d384d31f210cee19d8341069a0cdc60a433b86822fe419d8c6890f321e4b478a36983b008c76d4ba381f241121a0cbd117760d045d1430386060c441828f5c86073e2418190ae81fb3c1c07e81011c4d2b760118adc982f3b7483080fb1cd908de11b927097eb103c20885c528a123b68248edb08b2414a11bc8ed046d2e860118b14867b1c7c19e497b974225ec5fa48a3914621ca577cb07067e2bba5ffd5ff21fe1b8c87b48a5951e1642451c8a311492ea6b238940973f004c9134b9580462e524efc45b1d3127568788c7113aa2f424a6c45b13bd24ee49d894d067624e25cacf591e7e0a7c75b4b859db63ff414d9046965f0ab44914881852e22024f8ce8b1ece34cc7bb49e984f609224efc02d25f1273631892f88ee347641f740a18142080a324c771139a19244cc49cd86a60d2c63f47898f12273422c845b21ed273677e84571df126fe0f093b70e05269e1c0948f014926762e082308ee32f445de835912e119261a689e885ab0b54ab0461b8c36269c22b89cc8c37438487b843f21d10d3e1f786492a950cf619e861b04f60d3a30dc61b069d0cf63b8899d067a19dc13d499d937e09ec4ce49bf869e094c3b886790bba4bd4262804f2b4a008c8248e6b1f86413c978805b10fa26ac242938a910f14bc6604771849209ec30d95a5049209ec30d872122b2551497a84c52a5e094c4b2802325e2412473590571f863d242ec896907e2012c443452393be27ac29189f08a531dc4b33852b0a5226fa52ac3a90736316219ec33d22b1269e86e844521ad1e2687090dd08ba3bca1a8c9a7165d09265c28a55069e1c8c1a882490da629fc5908941160a0b849db805a84930d4453f8351069e1c8c1ab87891606263c1249237172a11dc2498b9e970b29545c24b9f94fe25045828b21162e083c1709334970b0d3c38d862494ab1c7c1a748fb9d0606147b6405b80b62e7a446c8fb016602c444648fb94aa02b447d4b73887e420a58dc64319612ade09d82fc886f008c21b48558dfe166224dc04f09351e263c488551cd5291e5d4969b209d272e02780ca857b03b415e433daa8a1c8419e4989804641dc82d82a71dbd) (ReplayFast.packedGroup 6 0x2204ace8a3903c6276c62e41e381e218ec74f41a3807608c42e085bf034604248c881930332065c26082bb051614a42688bb11dd5068e07880cd1102026c63690a5087905d6a6b81b7022a04340f2803b04ce0cd40278175046228242e08a83097e124c0d180c10236197c8d484bd156e2a8431d837f0711068e19a8597019a22044fc959d214a0d840d181e2897f00ec5048a8304621704a6b8115021a16642c881a50182197c8d484bf156e2a3c15d828b0a522a8c5d88ba48a53013c0788023133a2244b26890f0763054469041758e2a06dc13381e5251a00ec11885bf29e2282454185c1022a04343888367182a46a40ba8869097e02742c941e5836e53ac0f2850b076207943058529109b1c746184529acbe013c46d80e30d4a281c5cd957921150ec60f281b729d6142c0db8115021a079430592530b8216fca75803b04ce213438e835f156e1c8c45a9691134a305c1d8843d034a3b3422b852887633ab41d8484d822a04341de88db076e0694060865f235212fc1b38ab709a24e24906863b1e9e38f463f871b109918ee0278ac883cb182c0db92530b820e1401d833503ae3bfc1dd821f0e3a0d7c31d85530156013c0868ab7019a026caf4859509260794abc8bcb1eb24284185904283cb008c0278bcb164a25045028b23164205340f2460b836e53ac37c850b0e2a1c4497a41e3933a0e220dbc1b703c6010c06c41e3836e013c32d81e30a161bd40dbd3f3036d170e48e8d25149906de0f181b70a150eae027928d13b506de0f181b70b8e1314133825301e2141c3058e9f117a0d7c391871723f6239c2e18abd0756234a45ec60b01e2094c0f184c504ce06dc74f8553023a11dcac7955f066a22f455e88c1267a029c68e838d040616ac54248bd8b8e2832305c1e30a0e06dc2e3811d08ee099c011928d0c161c741af87230e2e3b542ca88e70ebe12c477688bc8c17099c0f181b704a6182a448c023009e583a305c04f251a276c2e384c52abe04740788c291182029c44884690702306c5128e631c4e116c3058e90912310bc462842c8e7706b478b41b783c6013c0db93f3112106de0f1955f036e08649b78a2a8d2f2c1c2408b2c87b70f6c026873a836f4fcc0f1958f2abe1a5c10f951308f2087c08c80dd0a1615f421796190e3a06dc55e89571726008c0c289408d2f078c1de86f90a1508ee2fc823a83c7557c0f18c41023a16a40f182191455078e02781e32d46013c0f18697155f1c4432d4697809e078c2f48231002a3bc413383670cb61a5c38a8c668d2f4a349ac41e39de2563caaf8aaf043e1c741af81e30e46046477a86971f7e38aa557cef129ae099c129804f01e23bdc3888aae933b008c4ce4ef79de2535c1338253009e03c477b8aaf91022abc74f8ac980462c2c59e928d059e2b2277bc71529ae4a340278ef5014e30a42944ef5871a580a778cef11de71c7438883bc9de34bd43918715077930a67768b5b1579183eac6860e87132c6461f8c29071229ea5e9c5412af2459a46fc26724a92296b6d88a48adf2f4c5e78641178915562b788df0aaa2cb2776cf190bce0c4c5c94e2b86fe2982714d00d25853466abc90688adf15bc46f4a7b995a30fc2318a7b191527e635989f892af255c714455b8ab6346262fcf571c5638d2506cc5f178927ee4fd8a510c12293a141d007213e410483a909d1eae13ac14146ad8d5a2ac24ffc9ff14193bae831906520b651dc82f4ee5873a2b7a770d58b16412676b2a8b3c85f30be417d8017133929ee44c8c9893f322042a09579224927ce0308020872b0e544fc8a7b13e53b7e4e285d10bae452276bc5e90cb12b165908a05160a2b144409579258d3ac633092c48acf237c2b3856f1659118e6458b190c8a32b2051c0a306f2118c3c246b18d622c52749ca4f149a120c5214e5b9d62096472d4e8f9d2639e2744c9c51d1245242eb91469d13174476b4e639d122894731941914c617648914e639c9e3a3c7318e910bf256ba512ca2522113b5e2e9914a9d3f39b47e2804b1d11133e2678a35946a3e4a744d05b1cda298c8334e3ba13a3ac412b8ff8899f3a241898f911e8a38ec2678f349d133fc48a48e9f099e40c251ac313229519462eb865123b2473a512d1071d123f7c267901c8ed71dac502839d16091dae1cd83a7146914862908a250ed514865ef852117b502962a380a49dab1c5c0d1859495eb2bd4224912c969b28b457b83911405179e2f39566964f013c593472f8bb61cba593c4772456281a515c04f2d1928a6515838a8ed728a42b58bf088f3013c3b54427964e109c23c8b4c9da32adc34b813e9d9f2c5458e855d16493b3683b90a1208620647ac4ec9a0f2400481d828320ed3b167e08fd31faa0a0c7dc4bfba0ca426c84c903f050640123cad08b20c2400c14e8bfa87971e541e54eb784be427a749ce5f1cda39ec1418e689caf40bc0478f169a7f34fc13182591cad38a674e8e93089238a24bac5f924ed12d600f84b512e931ee68088ba989b08fc99c4925924a22c2507c5d507d52496011958516a515fe50789250afe3132461c8c312913146628856918f515fe2bf8a0e9d6b50b474b4ead9eaa40fc185909a916b008cb01484d830a21322b7c8b50ade2d423b8c0cb00721dc22a5c9950a95133627284cd212938f671e909a93f30e9c1c789f89d53)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c14a85b50c991a9e0119564873343040539010817b023c3bf8747106a49cc05e83990d4d255e139809892a3318c7fd483981224d9c41c92ee927b2d0c4954359934a0d644e989f486b32f441ac8bba925f155c4eb8d2b13c521fe4e8887f12b208544e7454184ea150248ec61b1915236e2cf859d19cd018e1b3806306d50206018811301011596b6483f2899b284c266856491b3415c76d8b672091234ead48788919b23648cb48ab91562ca20dac207015a06d213fc27f175d23165868c53016628ea460d30123bd22f62e085bd1846516245ad1fb27124d2244dc71911751a768298f491db6412481b883b20b1126e0e9869c8933126c24c48698cc211eca51484da3be0922424d1df02391d7e8ef8120826b074c09a463b821a3984541460ba38e2c0a2cbc5971376314a2cbc21712bd164e0278a068b13013cabc456192762a5a2a5cb05009e3b82042c085049112ae2ff84aa8a8309ac13b833c8a530c2caa7451988161462267d61709450e464978647072112de75590768843499471d438b9d1a098c12c8e4e81330264a4a84b6813312dc9ee8098837f074409a4099896e0e2c21084cf01321c0c0e9811c81330e2c08e84cf084208641c580990e3a12dc02780c1037e597c74395132216057c5038b9b29424182267c421071612dc0e8811c88430e2c25b88dd02390e2e1c580990e3608642108a2a88bf01c4940945e88430e2c10c809906c21c7425b8253009e03c401c810d1cc203040e881d320561c0c74b8021098a1c6c0229177296608c42e0849923464ce4b8f94a11cc50e2e04c871d096e094c09a871b0716059c26286bd009e03c424c84610e222204a5995791e16448c88491251d22174c01683f114c61edc3dc800b009601343e1872b1fd2443493b8a670b6a179c210911487173bcc04c4175871625c41078bbc813312dc9ee8099023a12dca4a84b708be059c10c80991456026425b845f27fe309cb60803f2cda05d222fc45f043e02642678a2a88bf117c04c84b706ce099c2e38cc0899f1c8c22f84cf01320884b5f84c508ee12dc12980f104ce52cc2e388810a52008c74f4529809e2b12267c5890e05117e04c84b72abe563c22f84b7007e08c42df8267081a133c946828e899f12dca4c80992abe0f549de445faa36117caa341758e4605d41b3445f81ba057a04cc4b7009e133c22f88dd0132196c06087152cbe3a1c0af92f488bf133c22f84b711ba074c38180c10432026401c804f2cbe04847439513270e057c09c89950a9608c4abc854117a658cc8b4947722bd133e25b8039021a045409a8e61040603048d4865f06ce1c8c8ac44bf886a2c5222fc45f096d12f63178650896f09d40a2447f8442038c249812088a71c44b01443d809e26b424189aa886b2c842418b1e876331145278cbf0ac233321d5c9b719c10e4e09683da87231914642438b8422085c4b34389864a2ada1c3cae515ae2b6ca6e8ae881470c9c051820286fb14bc0914283936633f43218cf883cb013c9b4804f08a5068e5918aed160a0e1c4a0417b94a22924293891c82eb125c65c4145836e4ee40f281b70076099c12981750346087c38e835f0e461c5c94693f3046216fc2e094f11da20df40bd93172cbe0484ae09513270e051425b84352b4a008c8a881e882f71314078817b0712008c141438996ae2a5c0fec393127a2bfc2978b0082f7043423b84c501e23a7c0118389057e03343af81fd013a05ec8e58a3885073b241418ec5166a3a3a0d1c175098a07940db803b04ce094c07881a3262e4fcc11885bf07223a7c1d8838b07550ec6084858f29410eae1c0924f22a221e21c8c03b046216fc9f9965f262e013c011928d29e259341d5839104320304084951b2a2600842c58427119a33fa1c8c0232c9a078c1c08391073a2bda1d5c023009e403459042d5809e31ba0d1c17503ca06dc01d826704a6043408a81a327e608c42df838b0b821314078957305aa3a7c440838981820d061a0850a85ab170401182d51102243c98a955d23090b5602780232c9a22442e085bf01e234840a681e30182276c16a8341ae06197c50c42d58212464451c41e3804627fc50141a388ee05d426281e5036e00ec1338253066a03c43818589251a154c2c793f31412033404d83810346306c74f41a3809e03c401188912c9a2d340118d21029a280c2408a0a82eb21340f281b70076099c0ba931703461c0c08493f3046216fc1c441a382ea597c0f281b70076099c12981a327e608c42e785bf07120304b81956d051e36740f1834122a20b545af8c0c8683013c07880230756267429488912c9a133c74a896102a200a455583411f421d820f1c0f103c628548c083b120ce3d2c7e28e6d20d6009c44d43b1809e03c40118891076259321c4c25311020e241c5d28d29e1068e0ba81e5036e00ec1338253251a4fcc11885cf0b7e53c438a931707024a34b2f81a3039e5c0ca898d9d07162ec4b48804f01e2008c1d588912c9a133c2138e9502a200a47d08f370ec23e7a1c5d0a503c5068e946804f249e49141c48849145a28a4519838b1612068c23f8b368713013c07881e3142a460450d8d211e95068e4a8899282eb07940db803b04ce094c08694d702ea1c0c11885bf0b82068c24992110712042408d8193032e13042688bb103c50e26381804f019a) (ReplayFast.packedGroup 6 0x397479e826715690e6605f922d1c8a3d6c43a825304ae0e6479e4875a45a39147ad802327e63e540db8fb70bb221d4761845b01f223a243ac1b71f6e178c9f98f9510ea17644e883ef0f821d0c90f922d1c8a21d44d849d1a45a391443a93f31f2a06dc7db85d9089a110422b8fa31f3a3ec44dd83f10f821d0c91089b184d609d44d849c584ea2e7a4ddc4c5154226de9e685430b9234742609529027926c679e82e91eed21d69f98f95005215023b8c11d11e90dfe2f1837e8a73044c02845118226133a280c4692aa106de9dc85010a7239147ad80231d8603e495c8275036e229a280d2b90a2226c42f480bf04d6140479e8f5b004609f43b8451190ea26c49f98f95017e110c28849b19f6a14e47228f5b1eee09842f4802327e63e5405f93b91d8603e44d885d511d126c622186590c6a3e724c5c65f2bd5150629c8e44894b0994363818925050d0e7da80bf1eee1b4c363818913d902fe33385391c8a02fc7db8f5b00461294761802501f215047da867f0ba20d0c7cb896f1f2a34447ce8449136125be22d82948a8302fc7db8f5b0046129476185391c8a03e49f98f9508b617642a088e9aaee002c1f345419eb614e472282612dc63dda252d4eb017e3edc2528f9d0c5e3d6c01185391c8a199c7ca80290bb2110432644a5a9d602fc7db804f0a8219fc75e8f470c62089438f809d1f6a174429c8e451eb6098c3338f9507b200a414a84571f6223a47cb941f0d3e17dc414883108c21dbc39387bf085e4ea41f88543094a3eaa474c4690931150601d85e32546150411740bf817e21d69dc8ec2817f14e4722804f017d1a7e2ea82632392101229cd1df1eb6008c1348f3d0a721a7c7a38771856e2b1a34fcf5b0d3e09cc7bb80230ee22c84390871915ba4c9c38447719eb648b47da866b0ef23eda34fc269004648b47da804f251a2b0c59087170cd65c547db453984d23d6c01a922d1f6a1a7c36e85392ac6026caab804f0d4e3e8a29ccf9d1d86110c29c469f84d23cf47ad80231e8e0adcac945398a723e52018c0312be51816234940a8a2348247ce4501a8e63d1a23ac189128102fe7ad8023017d0e3e302871b09310dee1bd85750ad229321bdca531991014647493d700a2014cb814059a7aa016402e970285db0ffc3ed41fd978a0d2c4d041e983fe07ec0ed41c988ae2dca076cebd019600e4064809d285a1dc49db93b903a2074c38192f10b824fcc75a850101da1c8c38d92fd2d2e0bfca4e817906ce25944db861b185e303c5ef82ed18b103b60e993f3276e3ad428084c50072032404e8771040250b49dc81d10e06072497885c1091a495407686d325fa4adc1b1869f293a31a438c889b0a222fec23a8ecf093e115443a40eda7e64edc28084c50e064bc42e080ed02f212c48d1837b071e07f40f44947a07241ac182904683fb07f451c438f8e062a5c5ec802317f507f61c783a903f90e3e5ab838f186e262c2978c3881db1c0c4a3919312de03b451c83a9291e0e3c4c58c390a4e30ca4dcc9b90ad22792497c7b727561ee2180c1d30e050a560148294800f3934180830f000d06468c9892f032126de5ff90d5219e1b7c86949138e2a244a468cbef009e23424cec4e7005e056c92683f292f31184908493b81c21d7a1bdc197184a0dea491c09906d51cee39d8f9284130814104893e833f067c1c0490f9542141c657469fab82026c1938c248cfb1a0c34f460da7e615021e4c4eb253d0e662f19574849f0c94127437f84d655d21bbc6d329fd09c631289790679015613891de800f0dfc9f990bf00aa3bbc01d93b924aa0b7486589c504a643241bb83c91d0209a48228fdb004619ac2fc8d370c1a20a441687d7236620d4003828123ba0aac1cc43c986fe4fcc85f80551dde00ec9dc90cb06ee0b74864802912450dde22b8441218e19f48604055a7e642fc1e48055245a05b42468e8104a63d8c82280f9245101561e493f3217e00b41bb90ab2192243c740826500aa54ec7b187c103061d0c75f9044921f43241e493f3217e00b48ef877904d2094c82290cb1fb619ac69b43c981564fcc85f837f08b6116462b90cb218e17a431a942a80ab4fcc85f949500aa432a1bfc377215642bc1e4904500460f5c38e92790e2e07dc0fc837f065e24ec50043c9a15e0ddc855890f208a008c1e48ad7061a3d8c24694952a924324865866b161e1c6499395a2921f411485783772156008c1e48ad7061a3d8c246949525e2432486585bf0cd62c3c3899543121d265602596b286ef0ddc82295f11d024ee477780f900464ae44ab88a686ef2654865837727ba4324af88e810052015602a8923852a411202ac055089a115c77790c3026a431a1bbc3772dc643221bbd045219617441bb90af12463bbc02a95f11d023d8c01380f9052a19ac85f876129f63f6a491d5f11d023d8c01390cb05ba53ac92a90c9028a42fc822829508ae5604863437786ee00ec4c990c9124626569f990be932709d4913492386ee57c4491895f81324952491d0cb0bb20ddcaf88e8124aa099c7ed90450cd6248c75e82ad20210dde7b195f11d02432c7778055054e06b41bb90bf0bb2210c3e0874912bd0dde7778f632be23a04865916329f6094c13a90451fb6432407c866b0bf206142e8837692bf2e8c05d49598a8651b23bfc18509c2209a14ac66b0ba2)) (q (ReplayFast.packedGroup 6 0x517a173c18310e906ce77480fb211506c60d88f871d8206cc7d7427d89fe1aca0a5c04b22ea1b0417340b59f26061474e4011816a00448ef8e9c802302d492a8011131241dcb71914704c602d400891092a924c3c51a8a78816b5b8c8a3825304ce09cc7f78e9d009617e40a580b505560e4c11c40b587aa40bc13e82731d3a052c01381472dc6451c1338fef009641dc011825300224424ad98f170e7601c439c873d0e4e1d1c05a8091225e193c2308405224e11b433f866f0ee111b605a809127a244ba1eac2731d3a052cb71914704ce3fbc025907704a60f5213ec14b2dc6451c1338fef04e63a74025907704a603c407c8f1704fa56cc236427d84fa3af4817427d84fa0ada236d02f07ab33641c9c7770e8245d20a5c14b1f250b9e9408780829700fc83b802304e63a74133801122124bc49db85c12c66255c0768f1701f2228418490bd23460d8466088b114ba1a54b2b88b280235b8c8a3814b1e2e57c474e801104a6099c83b8fef01f2012c2fc83931f264bc42e796330d820b9c9a5439382963c5c1c981a5035e450c23686ff07aa0ef2236d5f11d3a052c78b801120ee03e4011839312ae22840a6887280230044af88e9d2dc6451caa4822d1f2658cc51393532179004600895f11d3900460a58f17004a40bc1128e572dc6451c3a28fef04ce41dc13180f900224a2caf28325224e42f41ed812b1f2648bc2e796330d820bc2008d6e30e8a3fbc83b826702963c5c07c80251cae0e4c991914720ee098c817822524d60ae43b98f93007e48bc9479633024a04e489e846d0022449a3b9c897029a21c23a2c14b1e2e5b8c83b914704be012c012902f01f253dc66c414b87260694b71914724aa52b401d825304ce09cc4ab80c520ee3fbc74e80ed010e0274ace8023009617e47c9902f225e009c15687d102962b021c9d6e3228e0e4c129826704e641dc7f78e9d00461d1478b94ad013250c4502914b1f2629f40eb86c10ee629ac59f82b706c6226a3a2c04b004603e4012874526961ce439e91b30e8e535405a82ab0122029c8974773a4a656cc5b58a2705560db485e94d50ee614a23a2c02501f202ac011902f1cae33643ba80b487270e4caa48f928727477c1c990bd2dc6451c74e822d26a658ca1c9d2551e2e5b8caf8822d144e40bc72b90770046089401591471d3a098c07c80b50e8a46cc66c8fef2bda488c89e8393224d040607c81011e4d03d6185868507925a943db86bd0f1a03d41b4479989d6176ca25478184be46ba3bed32324211cc623492108e5f09d498143fd805e13ac1fe46eb80764dfa350c04d0bfa095ca4f467588b619321a0c1cf013a150c9e689b71a3a17241a046518076487404e847f018d06360c686eb10ca200c43184f9008e07d20d8c651036206b479446519e1606bc890464d854e117a2fdc257176513b60c28e6c88bf1b842eb952685bf0b7c2dc86508847125474f43fd8e5e54ca1eec5d51ebd0c6684f868520810bc6026845e85bf175c3509295078908d60128798834f390473f85291d65051618d8319066a4caa094c02305be29fa093c25b1e5d023e04785d908460f6431881ab034e0094326884307ce1edc07987d72a6e198c33a884703ea049c02484f881ff290427683fd002a005c5c340f5863a3e92040c09b23d5017609282fc80a30174028844508824fcc8a0405d80a2112421d844127e63c5489a805d026a3e4202ec0510882112478a94ad00b901b62c785872cfd0176028844108923c5421d913513da441c02e806d21be0c348a490df0da64e8a036c06d1d3609cc03e934f038e073c040406d866a3af48168095044a441c01d8de51bc60f740138185028a54149ca8fed04a6012c83a94f3055a1e043be87410e6246ec0368127025204ac11c823501ea03fc0fa85fb26a105168838ebd205a0a748a48145217641d44f1913b2bda47ec7f6831d0096095ca7982ad236a08d20a2c31302561a14178405d8882112478a843b226a044c74d802720ea043408a89ed220e00ec5048a83028a069406094ad229226c43708313239a44ec09e802100ba4cec0c289f4828b41d401d8d2f13ea52b40a249f583ca1c5c448414582263a6c0a3814493db075ca569581289e044c74d92671f2227b40a2c18321be051492a49ed8df207924f1c12d06264f948e94075a1665192028c0511e3e18f49f98af480a301d4065807527e644b44f1914f08ae455c09a8f990bb206940eb911300a2457418989ec80a301448aa84ef13e9014602889f9830a2a1a4fac4e113ea540475149f59cfa439c0c389a493db1dfc028c0511d4501d64f1914f02263a8c9f9912d08ae455c09a8f9901e21764a9a81850f821d0c03a825324a9279627692d893c74fcc5b841e583ca013c9b649d784323a0a0dbc4e7036d274e2ec931093a300a417444b5802e12d24ddc0e7151126c631e8ede9267013c61648e987d245421a7c5d1069d19362ec864c85af086416b478b80be1e2a43ac3111265152e37e86fb1f05150656e80230a95027e04f828e88fb0a7c7dc4399809e11f21b2c09906c90d0e8878cd6836f10fca90407f80fe09ea0aac02b0f2606b40078154817f4fcc7ca81b71f6e3d6c1cc8fb5017e3b0c4b78540817f15040db8fb71eb60e647da866b27e63e5405f829504c60d0c226844108ae3e8c7ce8fb11376) (ReplayFast.packedGroup 6 0x137c4a8408d80d2094c046826304ae458c7f6408d80d2094c046825922c63942046c25322c63a6a045c08b00d2094c046825924aa387a046c08b04a64954717408b80d2094c92a8eca80d3094c034808b24aa3b9a045c06904a6022c95c909c8117022c24a814500d23f44025825322c63f1c11a80290bb20a9c1e2845b0f6e1f043de87bb23661d643a4881f106a02f40478c5f007e48bc95285c1011a1b8433a92390b620c242da862b2082468c09b831d047a03d407d82ae81eb1d24a6180ba811f05540d69586811702ac0348db51b6e051412991631f8e08d495c909d078a1edc3c6954918be022c8038a75011d022e129822b002a08b42df954918be4c3c0348a270522022c18c8b8306da5532047c45b011e2252034c25300d2552462f406f8dc248e42d885b90c121a6a034c14504a6097c03492551d8d01a6122808d028a094c117898f22c63f1c11a83450f821d243a187b70baa097c1268281092a4ae47e9806900d6019c79c8fc100de04b40bf961122e2537c7dc406f80520f6412984f9052a08b2034c25325723f4c0a4822d00d23ce40378fc10016289c23e83e680d300a41ec825300d203d427c8fc1052b289c7dc41498052003c00680b7029201ba140c3450f821d242ea8029062606b4aac8827001e534a126c14504a6458c7e3825f08b64ae47e9424584a64c3a11ac23509c2317a11ac253254a137c046422f84ca096c7e8417f9d5242420a2c253028a4c3c73d414584a639dc8b18e6f01de317c2758145002e00ec71194971cf2116c1e2817f0f7616e434086850d0620d47348e7505fe0db43bd8e5f2c221254102c2a7247105fe73b80ef18be051401d8e2304a639248b18e6f09d617541ec85f90446116c1e287b70f7a1eec3c693f10ede207c41a8e5f0c5e39c493e822d06da14a47348a27092a0c4c326414584a608aa077c2532a91023673d8eb71fa9022e7e08e6904be4102032c267117a08ba02cc6770df6503436593b4800b00149f98f78800b10ec0028e39130a3d2c23a8f8700b23e143358f3304b217640328f432b2a20a43eb91b3050101967a58f3300b23e14032843b08ea3e1c22d8ebd1d7501962fc84751f0e19ac12c85d92b2a5c9469b8829105a3aec00091b3106a545453482ab0c5253c202cc54b000b11d47c385d908763d2c0028f8512de19ac14a8ebb08ae110475e8f831efa3d0c0328b2f1e660164133808a80cb11d47c38f4b000a3e144b78ebb052a11047be809d007601941f4843b189e03bc13d808c81df11d421d8f4b000a3e1c7c2896f1d760a5422b8f8308823df42268f7f007602746278f65018e071c0e78ebd0cd60164045814502fe09148d4970d08d603ba0bfcf4b08ea3e1c0028f85052a10ec22b8f8312de3aec02c84411efa19ac9ed82511ef617144bc869e828b08fcb0f95f48117487c2de85bf0efa0932002cf4b08ea3e1c002844108b63df475d809d0076264c627808a811b42d419e82c68117488413590b50a8100162f18f4b0d4e00a423a8f870bb236246c588430f6e1f043dd878d0e861d2441a86b71d7603e411a8005017651ac9fd85fb001602340458f7d1e863ccc5d9806f0c72180413082050b9a3d9434083291326004c9849481063a3d7417982ef02fe1cd43ae876903ea1e5c3d2814506e618b442f46b78076264c23a8f870bb2210c3e0874300523d2c39d8f3304ae012c3a080728bf7012c2fd46a780463d2a21dcf4b0d4e03c423a8f870d6e38e421d93f31ef2115c220845b1f063df475d809d00762824541865f0e8a3e14b71873b1eca1c2c946818911211d1601484751f0e176433584650ec23dec9488f328d6f008c02784751f0e48b4ab48f8488771a9c23a8f871efe0474b2f9317087611347be8f792a72586c954447588ea1a9e5d08f4a8a2348cc935854088eb1d1423a8e392d9e3d2c35b86a71efe14443f386351dad1a9e3538f848e8b1c4c3a2476b8e2a12623a2d3b90bd211d471c96cf28821f9a35bc4750a9748b471c44759e9611d4a768ebb01f2008c453804f126649ac32d87170a8111d67a580231ef2152c23a8f4b0d6e4ae223ac4751ec91ade13a82671f0a3974799454b9ef213148528c0909b2152c35b42f185e258923a0c1891ec9147e3b58ad9176a0e8450f4451911a22ac50241b7836e482ca1c43bba95a042c4af41fb821652b44af94ad0dfe00ec9c380df01c208040fd81ff05ba53ac929851f0b7a5ba43a28ff502860bd43a084510e2e1c8c1dd81d7234e142449e44518cde0384086804f076a56a40eb845113b51dc684287951d3242323a3c0992a911bfe37f93b70a3d1bfe070803b270e04dc06f82010dfd001e00389468dff494c2de8ff48cdf038406e802300764e1c30788df0e7619bca5686ff29d61d148f789fc8e8b03744fe814305ea1d0454d890e8e831c7438883b68e7b42242fb907a8dff07ec0ff94132dd119be307873b0046042c086866f20c21bfc736473b84d6488237fc8df208e41a4833918104ca4fcca56905b20d600a491d86c32c6919be0fd860f11be0f5c07095b30cde237c01d938701c208040fd81ff24a616f4b7489d5065e1c4417a84548cdf008c82b829d1ff9183e01d8ed30a3f042c92a92530bc6255c13d42f1a832147c17844ff809600a42ea85f90c1d11b606e83d58d72477a1c9c6c304ca))) (q (q (ReplayFast.packedGroup 6 0x11470d8df10bd253246e682351bfa0f946dd85a10b3e368c12a87cb0dba36aa11ac0451c3636ecb678de91742110c038d3b91b0101166dd80451c0e08d46fe84690b42166c0388d61245a386464f866b0e3e3282038ce07008a08d46fe8d111bd201c46c0845b01f217ec5338da280e3381c02282351bfa34446f493d100e108d61408dbb0046096411a87c30cd61edc70c9307245a3582144c441174108d6220841d237a274a022cdf1046a358414487270f6e0a549e08044852b08d46b082890e4e20a414a8da30bfa38646dd85d100164fd214ac23507ca3582022cde9008a50bc6c042898b3e47dc9e78da300aa3862022c2351ac2381c2d0859f022603b405f82890f6e1c9c20191f7279e01146d18e1904d6203a144c02f0bb2381c1f783f10882115c26284d51bfa38544db8e0e846b16842cf804d08061f1c39387d30f6e0a246c0803b052a1764014825907de37f422b8e15046a493a14ac2891b0216842cf804d08061c9c4148de9254638642fb93711b750a262d0859f009a100c39387b7004a09bc140d3f31bd109be2ec945484c316842cf91c284b3110420e4245974236ea038ce071b762e8422b8e151b5600ec2ec809d046a031c078926b022a01c46f884690e6202942e28a8300be197c20b4071805216842cf804d08ca100c70c87cd0e6e1d0c35080711b4609844e28dcc846b0fa470381a503a602fc1a089f91c1d056e0ad811c845f094c8ef83350491028621c80a105ed04161098104833755e435440e58c0e002a034c0e500d22ac20adc65b01d319bc0904069809e32b40ad8069045e066c074422f842e083c4e740e9934a056c07280691956013c07483d30f62205c1178cb10e2258ea117c371191501a60ad80e516f201a40cdc355134901a60cd8069045e083c4d2422f809e03a41e987af104632643308463191611ec339419b8926088449d40e980462cf41708a8081cb056c5bc80e509d203a20bfc2d72a8d03a6074868f078e013c65689a5163224a43d687ab0f3620840cd8c0502de05fc1b38bc907364a3411983230e0a436c3888cb082ff03a40bf819b180a269449487ad10a61e6c347822f195e4dec98c9376845f03a458c804f195a49ac49990570e222c6a0cdc04f16320f1c6268bc9073629ea0bfc07b1da503a6a6394ad2d7e590c0bf40e596f2056c1e380e9033603944098b9b045e0cd420d8244845f08bc99c859312ae413a117c269023903960ad8b79045e13a407280e9033608d411f809904b2013c0bf96b1209d0966991893302fe483ca9c897d191508d607086eb056908be11a8b78833703a411a923681d3039411783c7009e11dc0cd849304b209bc20d8c1301d2008c3228281041e0cfc5468c108503248475889c282ff05fc4bf833712d909be4da834b17a909660cd822f092613a41e3804f14f5066e0cd80991a86194a0cdd2f505421b4a074caf1067e2512072c0e1057609040cd80e501c20f1c134954705ae03a455d826f11250916369833a83374a3410c80e102ee0394117823f1c62091412680990335093610c930102260762122c21901c208fc71881772ada350c0cdc3031791039610c80e1032e4a34120819b01ca05dca2980210276460a0cdd28d0482086407083c7009e0ecc11a95470182075c480865b033604f414483b90866026411f83c727e625ec48e423584d24a32117d28d078e2ec411780e5046a08f611e839b07462f9a11ecb41073e2b7a11ac21901c2275cb6d954702761ae2117c22f07423b92117ca050736288a0d3c851174105fe19f8c0482b730fc38e815a82ef232401980390231056e6188c3e82ab013c91680990c49054e011864324490526202804d293505165b4950d1579049e3b184b12cb103d607a81271c6903d613082551c6503be73c81831eb102f61cc8a06817714bc48f40b9821e11ba047c1a5011e26d40a9896a811f05340a78bd4811b005c17a89fc81171c7c32d406fae0605dc16b4069809e32b2007c46917e9002e12991df04a601a4011808d011600b404780bd0016096400792b9084219ac1e2845b27c21edc4e68e530f1a391caa4930f045a49f47198951144e0db42948e4a801f01a40058259011a175405e808f011600b401182530716525c210866b078a116c4a693e10f6e1ef43dd89cd0b72394c3f7881f106a391c03785b112a21b9495293951a7e38cc00b853d1caa3454256400b817a023c045808d00d2094c077800b2572396a005c38b1cb200b4055802304a60f1422d87b70f8246cc3ac87490172254495293951c82492c00b87930176002c00782c905c6056c4a683070b6a39fc11e831d233102e61e287bb106a1ef440f87c10e921edc8d9845b005a008c129845f01ea375491c83091c820b8c16585b51cfe48bc05c85c10016468c18e823c81df01a405e8e59011e022c0468253257210841e287b70fae1e346768e652a924c3c116822b0b7e289c00a9485034d02f60348253017a4c3c4a840bd80d2098c12b808d0116023c07c80ef1e76008c12980bd071603d495c8ff881eb0c4c22d86e105bd02f601692b91ff20f1422d87b70f821e343a493fb28d63ef47f9927d06da0dd42948fd8811f02340348253017a098c12b84e1011e3cea05ec08d00d202f407a84e11c8103d6129808e817b0234034825304b21384719808fa54a) (ReplayFast.packedGroup 6 0x37fc403880b0f861ef412c83f3239e37cc0148d93013a355c076813907a901c601b94eb1aed00de01b800f005638140388e010dbe0b7c1704071806e003c0158e050bae01c46ee802d08b6137c1f982ad0f7a380c3ff84df0b3e166c29885330d8a371c91693dd1aae06146c9407180e25af46ff416582720592038c2e1005a0d0201bc00f060601c4016845b006e0814191424b8b3a323a102c20500e2003c18185d708b60b2412582b506e636442788c8a856b00b42eb845b07e61ef440582ef0ffe365c2cf859b055a38449ee82b51b91092e0078303040a01c401685d708b60fcc3de880b05de1ffc125800f0606081403885d708b60b241b98ba11b5d0dce2ce96fc8497167c2cd82ad1c2248b4a7c8d5a80e34fcc0388205001e0c0c2eb859d0b3e166c6ed83731bbe0f7c34195230fee1fc43fa87830f8a0dd424c84691bb20c646cf838b28da21bc6948da526e618c4a9b85bb055617c42fb824b04d637921c5c0711bb60dd4007830306e6377c24c84691bb211ac10295230fe620241778de10fe21f142cf859b0a8e10a41c58583071e346a1c5cddf2a461fcc40482ef1bc2167c2cd838b0b0a0e646748d3114de19040578d2d009e241a1cccdd91bbe548c3f887c5071f4dcc34383191b3e167c8bb82032612197c6f28035275235421c5c59b19be348c3238b3a86eb003c181820506e6377ca9187f310120bbc6f0838b0e2a0dd21c5c2050b3a32a41818205001e0dcc6ef952300e2376c68e87f310120bbc6f085ab0a0e162c3ef926686eb16842be858119160dd46838a5f0c8202bc682804f11f90dd62c0857d092611421b9c0711bb60814181800f0b3e0dcc6f086df08ba10044058837284e36941ba946d0e2a33942588cee86eb166c1b88cde86e701c46ed859d0b36150c2d48cbc80e30c0c22493f300e10dc62ce859f0b3633a42588cf0840b003c2628309040a137c25c83f71bc108162628303001e0dc426f837329b204e41028ddb2dee17246139530840b13142d0862f0892516c3e1883302ca08146e74373898a137c27194d71b190dc6a8184df05410d0622d80368653008c6d64323974236ca18cc5a10b3e4f7a184c4db001d0c0e01583031bce003c19183091bde0ca46af83411c2e178418c43418b3e166c36087ed279d0ca601583031bce0c8c1848def001e16842cf859b009a100c3e487ff0a6214cc36081851c2e4f646cd43238056003c27184db1b365364709430980560c0c6f38d111bf60c246af85ef063300ac181939b1bcd0c2601583031bce17bc015859f0b360c6470683231b36061429987fd10120c24b808e12864713d49984319805650541fc8d9a860700ac00785db005a137c12282c91c2e37ec18c8def060620bc70643198056003c1228e1709be167c2cd95330f6e1ef439387ff04c214c46af86c51c42372a181c5a10b3a17fc234840f193a12c464c42ef88ba1002171c59f0b36366470594f885b70a0413742cb8b4216742cf8cd319aa12c4668429b89be003a122c4df04a901c65d08dac808b2e846d8402b808a00ac9f993b9001e01c42f482450536176c26f82c91af610fc1568d7d0cf20b2c4ee82d7a45a351a165c59d0b361edc3de87c3101618cc1778576855b167c2cd86c10a625294507429ba92a3632122c00f27724fcc022824500e335dc0388ddc848b19ec37a865a80e3176c26f82c8808b0b5c01594951b2100ae9f982d72772003c1228071005601146ed84eb04ab167c2cd8254808b003c9dc82d727e6138c038809105c616842ce80450faa109431482ca808b0b8c03882450ba60b6c04885a10b3a207c40583091bc201143ec8633084a36942dc82ad0536373a156c313278d01161818044853717a4a3d40458f06174c16d880b061237842cd8da5008a478c0278dad004620941568d9f130a354407c871f115901166d28dcf035a0a6c50280450cf6196a184c59d0b36111cafe4071848a0b8c6b88d7500e21f543198d67060718dc16540718cf6202c40f84eb0cb61b6c0388d7b23c635bc1898c60848b0b8c2cf859b09c609146ba8d7d0bba19e4a0d94731212359c36886bd0c6635b43ea82f7830e1ffc29a42ef9ace1b6c9c6424589c60bbc6ed82451bf10bce17987bc848b19e4239941b0db6242416f86d10d7a37dc6e291e3062209146e842ef85de176c16442ef81220bbc6f242f3835e4f9a177c6790b421674239941b0db618a448484250d7a1b443ea8dc3103e0c442d942e39aee37cc6ee85db05b713ac16442d7a772003c16b8d7705b60b869f98ddc85b70b6c36d82df0dea380216dc63505b50b7e2ce859b19b6116427296ca85af18d4165c5e90cf61962164c443083e1f3ca5c42c78bb654cc8f387b90b6e20aa15ac6c50a610abe6bb8e0108b23772150c4c91bbd0a56a998281a3ca4f3a12ac81d2a6509162cf859b035a061c29a880102ad020e2498c9880e316742cd843f0aed01162ce859b1225003e0228e1b00e209140418dfd1c0e4fcc6f484591c2a003c6f884690b521262007c083001e37f211ac1a52931003e9f98de9008a386c2f48635001e358470385a12836196470c86670d3e36ea041c28108860912007c25500ae381c0228e1b0b4217a401a8235245a53240418dbb1bfa38646e682690c6a003c9e884690a02368c76c8dab071e0ab43638b8a84ab)) (q (ReplayFast.packedGroup 6 0x35f402c8d7f0bb20fc203ec5d507e100ae0388d71005e00c4262800f018e35fc0158d7b00b213bc6be8d790baa5bcca5d402b80e235c421f802a80e300c400784f30bd635e49cd94151a8d00de2ce859b09ce00bc2ec84572d9900c60188d7b1aee168426e80371ae201c46be80831ae6322c64c843f08d235d2038d22d006235ec26e95011a8d00de349800e8063003c01881b91ae100c62708d77001e00c46b8802f00e235cc03e8d7f0df600dc6be8083850252aa03ec0c71aea16742cd8ca91956150c2a3871f0a36223a038cd711aee16842cd80711afe031c6ba84690b52340a038c00f0b361bec0458caa806f1b2c35740318372003a015cba11ad1003e9f9800f00fa00acb63829b005700c4041807d0056003c01b8029027201c40528135022237ec21f809a822300e4af940a580fa00dc01880290272020c03880390056384c06395f31bed026e00785db07e61ef440587b70f8600ac2ce859b026a15dc6fd86e30c66375c9978da880e301f401b80310052003c088802b001e365c09a8d9a806f020c03e80370056003c2ce859b1ae2379c6f086df00e2201c04d4071806e35c4007802b1bce01f46f086df010616742cd807101375be42bd4071806e35c4041880d109e03b4007872700e200ac6f3807d1bc2050c6ed86df006216842cd8d8d01363764234850b1a061c54683409b8b42167c0268405081237942f885b710c2538418886bd0e5e370a018c08300fa00dc015800f013635c46f38de11aa202940a180311bb5050e22287e4814b026c03e81548137003c26f809b010601f40528d5b028603b46cb4143805601f47098071001e00bc0638df7013a2b546f682951c2220f46d083190e4e1edc1e440a58056003c052802f026a357c0a1922d1c2d050e007802f04890296041809b005602940768d9a814b003c2ed8457039e202c3de83ea8137003c041807d00e200dc0158d7f1af6351c22b84e50802201c39387c304b235d44c28d65063235cc15687b31af9020e03e800f0106026c0a180a509ca071a052c071005602920e3c0370056003c6bf8d4708ae48b41568d7c828701c401b8d7b0226356a041c08300fa01c401b802b001e167c0a18d711bce37846c68115021a1b7c01c8dad2056008c0b491c523da18ecb2b88cd168d0556b63800e828705540a141358bb604d20aac00f09be00a4007859f0b3627740e382550f7a06243ff880b0a621af40e78dc902aa38420e7c4570801050e014802b001e384c27281c704aa062470b96e31b9502960898d4d014a2e8209cc00f0bb600dc0158d7f1af604d622b85650801020e0a3807d00e216842cd86c90a16020c65540a59ab6115c6af409b80e200dc6b881131aa101f6038800f0b3a167c2cd809b014a01f409a8d8d09c604e40898d51030a050c4e789e1096227620a1c5a10b3a124c4e3857d138504e609c80cb013504d603e8f53013501f604d80a500fa363409a807080fb003c05282a11bbe548c3f7884b0fee1d64341802b1bce175c04d8071025a474c6e781430cfa4f1c43386c51bca35446e18279022601f48f84143814a026c00783111b8656044ab92548273003c01580a51bce026c0eb8dcf0dc2074c6c684e3065204e42c58715168104e62ce859b1692161c5a840a58272026c0388143026a073c0078205014a35540888d90840b00a40178d48814b013c00784df0b3e166c12a882f2a661ef43ff85310d8a029408882e31b2a361c9e680990c3d050e09c809b039e050c6aa92cd014b08146a4405f88d212ac05284990b56017a102c00f09be00bc12a8d5d00e2167c2cd83c9105e1edc3de8d590e4e1ffc2a193cd0a6248742df86bd0d8a11a46a78d5306325b846a5414380e2003c01489dd02221edc417872704c2050c1028d9128763652102d2cd1be9073e00784df0056073c0148111018e20bc42241cf8056357c2208ba11a99071e26f859f0b36529c4ee41439bd64b346c7413980e214e404dc037001e35c404d8d63005e13ac12a8d7d05ae0446275859f0b365bec4ee40c784b21f3cae2409b806e003c04d8d7909a6548c3fa87bd018e27746a340c7806e003c9168d7d09a6545a04dc03709e20594063809b1ae9031e01b8d6f09e201c42ce859b0a8625643968d6712c235ac1b785a91869026e0078037005635fc6b786e10b36110414d8ce50e2a337a038c00f0136138c6c980371aee026c038800f09923d4c6ff409b80e200dc6bb802b1c0a003c04d8ddd007a031c6ff95230fe61fbc3e9884b25b213ec6c991d31ba602040eb8da70c6654e46f940c780e200dc6bb809b13ca377204dc071006e35dc0158e05001e026c6ab8029018e20bc6ff40c79aae00a42eb859d0b36044406383f30f6e1f0c12c8df30a86194467840c7807616742cd84410dd637cc04e8543018e4874328804f01c649ac5c88d391b62480c1678c748223175c0d281d303ae364c6e983130efd026e01b8d77007601c4007802b1c0a175c2ce81391b2608146ff8111034a073c0e381d723ea374c37087571b7a050c010848b013637cc6d38441053a521a088c045088237cc04e8d45021604448ef813d0d71081601d859d2a461fbca5e884b1be6474c04e91eb1ba504e601b8d77007601c40e980ed0dfe04448e24071801e00ac70285d7006e35dc700830900e2377422b91bf0802) (q (ReplayFast.packedGroup 6 0x1534022405580f2038c06080c304320a1c9809219021211c42c38045a41a4f8c2e293ca806f1c542c9402b823e038c2c9400f84324ee440d811e8007000ca56800e8007026c02285a900aa00ac01b808b0006365c22c824a80ab022c0018111014a00dc015800f00e2366402c8d9b078a1edc39380831b1e098418c8d4900aa360a041c08b000600ac01b8d9708b202940228469010501c601580370116000c6cb84590222029402285a10b3e04d46458d8f024e11a464d4003805600dc038845b0136011404184910926000a041c111011600dc1f485a119a20b2c2814003805600dc038845b02220294022849d08d2000c0638c8a800700ac01b807108b6026c3918c3b1742022c2cf88db19d6020c0018a56818f16740938c8e80e30294022800f0272031c088802b006e00b42ce859b00e2384c70b8131078201f209cc111014a00dc007859d0b3601640388e13026204e202cc67700b104d601b85d5005600b414083ee8223022c0888036814b022c01b8135014a044627084d91b2d029601581350222029420f87c30f6e4f4c01b40a5826a04440458037005616742cd8df71b2202940d781398af2202c3de87b4826b01142d4809a814b022c01b84e11b21026e2cd8c910056026c059859b163d026e04d859b1499000e01580030e1a06bc0d68ded014a3082098c08b0056366c0d78e128137166c04d813100e23242098c08b01360784007859d0b36179437e865d0c6a4adc09c409b8b3a166c65e800f013601142c2867b0855026e2cd97050b0a3244045803707d200ac2cd844308b637ec6cd8543121a32aa045c1430116026c0988111001e00ac01b844308b637ec37d9467026a215c2a84131811604c20a1c1350136003c27e84f70a9104e60888cf0826b16742cd8cbd0117026c007859d011613f40888c8f0b3e049c6464111806e00ac22184591bed022e04d8037005604442218459011637da088c59d191e026cb4b8166813704d404d8b9d001d026e022809b022201c400784f7027216842ce851308d2049c66a41398b3e323209ac09b022201c4098c59b19210446022800f018f18d42f286ef0cf6195204dc0450b52167c2cd8cb5008a026c2348173001d026e04584990089022e2d4804480e300dc015845b08b2384a022c02b006e01c4702845b008901c600780711b26022c27e93b10b3e026c6ff859d018e003c0388d930116511c6de813109521fc43fd859b0d7a14c204dc0710116003c37d85e51b2613f404d93c50d96380a063c4c7006d022e01b83e9055e0112038c02b006e00b42ce859b0116381422d80711c02139c179943c814b00ac01b802d05b501c601b84e1001e01c46ff84ef005600dc0458e0508b617642ce82c91be6150c66e408b801e01c46ff8689006e00ac2cf859b014a380c06384ef011650246f986bd0d9e110c20f8dc70faa138417b40c7805600dc01683e90b3a166c1578e0109ce06bc2bc880b0f7a0fb2052c0711bfe00dc1f4802b0b3a166c2ea809b055e380427381af0782511204dc0370baa003c015808b272237ca045c6352a62007c29e4071805600dc016800f09aa52ec3fa87bd078a38142f280710df601142218df3278619dc03e8e0280e300dc26a94bb0fe620241f4802b0b3a166c15795fd1c0101662ef8058806f0b8401b802b0b4216742cf859b00e232cc65a8c9b0926323447780af1492020e2c08199043a076a038c03700e23634170802b001e16842cd8083011637840d78a45149a290c248844708ba376c6f385e500b1022e17085a9010600dc0388d8d0b3a167c2cd8a4d197a022c26284b11bbe52ec3f887fb0a6614c40a695bc8117166c0078071006e36340158a4d035a21546e74083806e01c46c682e1010616a4007859d0b3632f42c289ab25ea061c3668dc2810701c4170802b0b42166c6f080830116327c2348ddb088e3242045c0711bc20b8401b802b0b42167410e81db033232742348c8f088e376a041c0711bc20b8401b802b001e16842ce80830e2a08740ed81ff033232742488c8f0a0a11746f34083806e549400785a10b3a166c65e8c9f254e06642f68519265901c61708037001e16842ce859f0b3617ac03880830aa6022c04d8cbd193e32d49538199265a076c2058abe813701c4a92821d03b60664007859d0b3e32cc9b18516811701c42a99525001e16742cf8d11011608740ed819919664d8c28a408b9a2201c42a99525001e17ac2ce859f0b360fd465e92db1969020e01b800f0372365c00785eb2736356c9b1808280e300ac00785eb273616742cf81b907ea46dc9b184c5002e01c40458d491b2e365404d8d850d1652dc17e9389238e32ca04dc5a10b3a04c4a248d0f0fe6363c3e98d111b22111c20f408b835e356c041d4151c1101c600781b90b3a167c5248a4b26d634442a440598dde4f0a015c02b1ac600de9db800e806300fc9cf402b80e235c401884c51aee000c0f980591af6026c3db87ef297635e40158d7f006e115c3728ba106e20b2c391849318764b2c475402b805635d46bb8635011600ac6ba86350062131404d87b70fde52ec6bc80711ae235dc0418d7308d2476c216801b0962104204dc02b1aea01646bd80711ae200bc01884c51aee50f46bf863500fa022ea0d8d7c80b301c46b8802f0062131400784ef1af252ec3fa87bd00fa) (ReplayFast.packedGroup 6 0x3e0078007295a1bcc4df400f8de2001e00c800f0e2e0254022802b006e07542c780711a12001a022c03700e2123402240378056163c2c38553003201c400787170e2a1c4c45d80370e02539471f848900a6026c03684c12db62ae400b801f285a0f8448584a300b1026e95d8aa280a72f945bc8bd515be233c5f180b1042900de01586f90e26003c03880190e2e22ec71f80370bc601163888be0806f00ac2c794d70e26003c38a807100321c5c45d8e3f24a6011400780190e2e1c4c45d80711d4205141c687112b5100ae015801900e2003c38b86db034a00dc02987030e224fcc1d9871305f222ec7a6809b0a160cea04dd04920b23d243ab903680a74fcc00c802b00a600dc038871701364ee417c897b0d3902962f4925303c1026e00c800f0e2e025638988ba80a74d5c1d9935b03c100de015803727721bdc0f0403780560064038800f0e2e1b6c0d287030e224fcc1d98713051622ec7a6803724a60b7401d85c100a6412482990591e9241543ab903722e24144af98683036e4132029c03b00a6475419789fd06b205c404e85092c5e130a029d17125620d6201bcf4d034a549446c8359175a0cba015c01900e200ac00787170e2a069438988bb292a1c0c38880370766014c9f992f104520a2c5b485c12996026ca8f8095184e1314afb88d881374bc42de85e30396070445d96e9094245f4844904f211a40f412e8fca80a75254381809b0066072c0e0800f00a63874075405380a6080a04dd4950e06072c0e083b3006e003c01580710e22006438b87131176069404d80e727e64bc41458b690b7a1704a9780a929965ba421491d5293a57dc26688d88137525438183b3003201c4015803f0396070497885bd0b8254bca6589fd2dd10256b3689fc80af015c13d4019812a1c4c00c409580e24c9c015401980e2003c38b871500320ecc3888965155212848be8b99209d006600c870300e2003c38b87150e22259426780950046307c45490a7259e433204ad04f0912525471f40198e26025404d920f0df2163c00787150db606948be94d71112029454994e5292a17a400c40a599ee2e8483f906120de422c77182a7107102863b38ada8137161ca868902812b003c389858c80e31c4c038408b8cd200a41a740718e2a003c2518070810717e449740718056099c13a827300e2094c0078715102a020c844908d1ea23f2c0a58e728107003cb8340718e225254038965700561c5c0418367047e00fc52e40838e2a003c3898815292a01c4b2b87150e2e003c38194b30e2622ec0e1803f184e4e749898fa909461dc2038d49503aa0ecc01b802b001e1c5c38a871327e64bc43c785c129960d9c1998179040231ec5b4919280a7014c9a2402baa9205b438b802b076601c438886f700464954115822d002a16fc1488a75172a0cb4a7f836b01b501c6038800f0e2e04a2038c71101161c5404180711675022e262808b27e608ac1168f4d002e1704457408ba7e62a8a041c71701162c2c038c0710b1e00ac1d9871706ae0dac041408b8e2e0d5c038802b070a4d543d487a1011602541b58b7e812b0ecc57e838505d645c48fe92ab1671022e9f9829881072dfc9f98bac80e3003c38b88a114f20d2438891df12720dac94c402ba57200aa022cbdb188e2f52015c717008a495463c82bb057200ac01193f3045608b40a280150b7e18541488437117a5b6a022d255261a0e34015d6570e2a231a007c02b295a01c4022800f0056043406080c30226086438b8703076607145fb808316d6494c92a926b0b7a5c34a974083822646a41b24071a77200aa022c715001e00ac2c780c301820434b81865f0e2224aa015d3f304321c54515802b008a07542c7800f23be043c1264045843201148c581df1182551a022c0450e2e0ecc0388541264624cc93e81a680e31dac0074045808a551c007871501c61262022c715001e477c03c821910f6043c01595f10f4601ec0b483b30e2e069424c9495008a0a2c1349338808b2da426288d90e2257da015c02b18822304aaf402b84321c5451591df00f601e437c87e2801f086438b8715001e550408f80e301c203749f9802b03b6555444e8587076610bc67b86b080570864007811f01ba0384424811d00f655048fa965d00561c54b3696db008a163c0ea8a611712231a02ccb8907fe390c57d40458432003c08f80dd1092047403d954123ea59b4b6d93f301c2597438b871502be4e7495580a10d6100de0e88300801f003c0618037116e216201bc00f0186013c0158037270e049408580df01c21c5c38a9357008a46e4a3f80592c5e584c02780f1200641ec8378e73044a00a483f86b1012a45441ed82530c4101660278d9d0e222422022c00f01be00dc02284130c06183a02ac10b077609ea022c00f021600ac38b93f3009e1444844907b20de39cc022800b045e237c82740458052175402680f105e1003e00780c104321d7c09086b902765b6c03c80c322d64a1ca95400f84321d7c09080790182030c90c9301050e1c5400781090b1e0d42007c2190ebe0484060802b006e1ae409d900f027a4aac217807901864864208922d0e2a075c00796450046422c39e908720fe4214a5681ef211900de10c80448057086438a802b006e0116071875f024201540e281d700f2038c06080c304321ae490c813d08e2))))) (q (q (q (ReplayFast.packedGroup 6 0x220446b4041809e02c405487172bce57c4054821f07ae1c748ef87170162008c020877900f6415c92d92f522b212d423686b9032a080c0bc80b91da6428205cc311060a3d649679042815302c401195f100821de491680b913aa415c82a80eb0cd2013c66595dd015103ae05c8779008202c44ea80232be2413c08993f31d421f6a05cd22d2be20b0a058d5f1008202c438e80b9009e12fc9168ad90da61c4434780eb127e250c46181e5129e085c2d3839f270903ae58a8b05240a2c9205cc041163d02c602095a4815310f44d040a1a13a1b048504041abe2010203cc8510151010603c80b9008202845c7864f0ef2320c05893f30b522142058c7150e461de402780b10e3657da058cba12af2415a050c16900f301048ef807b26fe1c8c38a83bd1102477c03d8221008202c40028779171e01e432780a08163536c8e28163026607fc0708e2a81430284521407980822e3c32787230e2a0ef44408779009e01e40a680a1138203ac4de40a1a7e6179a03cc147171e013c2b781b1222a41a401189150afa0282020c1110216477c03c807b08de043c020809b0b5204c2020c7150e46088408591df260211bc0878155076e0db45c7877900f201ec02784c50b161c6c9b7813b1cce54fc0b6964b116a010499480b082db1de48ef807b009e50442168be9016105560ec858b03bd04ee2c5934082171c5439191df044201e408581550222162c4808101027654fa088c7150e46013c44083bd0a2204420aac10b02261c54391922d0ef2026c0b483bd02a905a6089846e82ab013c44080051c520a8a0a5c19708a9052682f905b088241a20a2c57d024d01c60388ee2828722e40f0413f83f6048209cc0c123522fda098c21928b904a60038166820b001c32d40ff8c46183430e40f98c1a041207ac143027e3db407a8f7501f219e407f8eb91e922e8422192091ed503e67b98f4901f203d47ba87791c6e03fc75c81451742098c2218f6b0c6a342c05f85e90caa1b6c7f540f981fe3ae407a8f750ef238dc09f8f6d07d2199c19e8f49174203e41318443255e3dac5338f6881ff03d49dc8f7481eb03d408b8f4881eb052475c80f5013a04e207ac13902923ae401d80f50296094c4b48e371ee604c43dd88350f721cac09f8f6d0bb23d2413d80230cd65a549b886111ed216d435e8469252227cc325921d0cbe1b6cb7684bb033a59c405f40f58296178c1f480f506fe09ac38c827081eb052c71b812908823dac0a48eb91e9200ec04e8f3101ea47a407f414b82923ae409f8f6d0a7205120a4c45b025105167a493f3028a3ae47b88f6708b22e820a2d4eb1ece3dc409f8f6d028a3d245d0843f1ed61814a0586351ed211840a4941b1ee505263bc8e37027e3db47a4896904c61a7c0a4866701e2133a0a2cf7129d63d9c7ba8457025104fe09f8143a7e63d9a09fcf49027e3dd42268ba0827f04fc9dc8eb8827f113c09440ff809617642fd80ff283104e67a482891ed504d612f8974826317641f780ff07e104a65d08f4881ff03fc26281291ece116c2208457089a3ae47b58f711eda26dc26541298d2602fa07fc4c50d1e04a42648f6f09b63dc407f8f6b08924b6475c4129898a3d9c26b89f108b611042268eb91ed626dc7b641258046250208bc1170e46045c08fc0230e3a569208bc129009e485a088c111009e08dc97541118cb6346207ac0f51c6e095c79841098d0a0c2cb524105809e0212080c21925f624040f08161180503ae36d86670cb6250c3218a4317420eb430b40e78c4a427206dca6d075249049ba40c788fe5b0a05dd0770f3e41b2051c93324d5027e84482651ce5026e0b3821902ed01fe01e92a325c61b4a02ccb7b00b223ca02bc60d009e015c03f4055820206ca021c5db2d710076b3f8a72802f17b400b94c9295a047200bc09b002e01540fb81f9022e2a0c11886f30e2e1c441b58275000e526434586b5098a094c8c3928d0de21bbc02a822101e2005402180a7017621440d382cd1d3e28dc1cd8a20802f026c02a81f703f22a0c23b82210de61c5c00383350d1653348b882ff05f653bc00b801f003a4a3414993f70e2217140d086f1013e42dc20a409f809e4dcc92e80e6813701540fb86f30d160e0417f801704610156377868b0de601545c08785064e080c1bc809b24a6557a04dcfdd23bd01560ff80a327e6001c379868b00aa04fc1c08325299a027c04d86ab0d9e0d8448a800b072a001204dd1710e2e001c502820901c603740ff833505d61a3c04d80c71515027e34581ff0de601541c082ff002e001c10082be80ab037410080a327e61a2c0758717013e29842e286cd230e0dac38a80bb2542015205dc71706ce0bd41b586b901b60472051d3f30d1603ac37980070046041405380a30cde2af436692f10e2a1bc41668a590176296a051c0a317010416929838c81d74a34070838881cf256c0c882cd0ae1036e1b383270de643b40638851134e11a457040c78d161ad4277860a813721e404d40b18162008c46989da81632da4afb91f88153268464a80a58a4e323204dcba1140a250c56d8b07029a0f2c18b4095924e246c1a6891880e306bc7a8406d800e032a02cc0d70209003e1b78afc800f001c00786fb0dfa4edc052400380060632029c0030c4d011600183c2806f000c3a7402b800607d200cc0030e1d) (ReplayFast.packedGroup 6 0x255c95c41598e464ae41b1871300ca2054251815882f3142c364806882ef008c32180ee82e716940de41718bda487a05dcf23039202ea00dc21903fe037406f815f03b5004e009801b048e4b5a028c16d00a1042e91695f10da61c8c08581711732427a0b8d22d2be21b4c391816d153605c400084a30e2e059cad28643199d05c63348cca82db19ac0118b2082170f9491691df04e643fc87d810a82d3198ca874167809e571a0b2c55d0dd104c64d9813082672a7c099416380e203b201ac0e9006905665cc8000826738b44ef8eae819f1c6406740c9902a000204bc04f0196056401d804f2be61c649f980ed000e08c4a5693b90b821c7c390942d2ac603246348097026620445fb817914fa24aa099d55b08aa0bfc0a48fff178204ca0acc04f0076558ca168c690e422b720a8c39d0736281204fc151013d0076277801c82ab097c27f413b83f204ea046c4f102c9007e00f808c82a3026c448414f89be28c20a0c023036904f601181dc827708044664137859e316a09ac29f165504ce5ae827f15b504c61418b30824b15a4753408f811e290a074c0e90239046e2518000811f059c0474117876e001c1da40b98baa02e2082c04f02090456493834b147d044e4d6852b1989044604d85408213043c011959702122b2a087c0231249042601195a10ff1023e047800481f303e460e81410046414c2f492f101ea06bc08493f32092116432d80071485042633d814081f3050401186f50cb653d42399055170a199c01180f920b217a401193f3045a1de482482532dda39aa07cc71924a1000e342802d07b20c2c41d812b07fa0f2440c8f390f6e06ac0be878d000614a203fc02316a62444588807f159d03ae027807f2ce5033e011835a81470054a96945c80eb001c03a409f804656644a5409b8136008c03f8007251a08cc08b841b0e2e147c0d1409b8e2201fe03f809b0e462e6204dc07f17320104092807f013e045c9468241046649ac20d804f0046088491b847f2d7e2c8c5908b250346241458b937b070a22045d0879d023607b458e407f8046250438d8117008201fc366809880ff010403f8117251a090493580e10136033cb5f8c1923fe013c36592a30fbe142c283890111ce15143c5931e8137026c08a821903f24a3493580a327e6008c57092b327a22b8c0d3409b8082086404d811d11ba03aa04dc023009e12fa03fc0e101360aac0348117251a49ac20d80a301f201fc08482210dd65afa084c0230ace28140a7804f0b323ebc295812280ff045c070954701860424971809900fd042610c80e1251a0904aa38901027a0aac03480a3009e066a07cc71d0046350c5d480f502a22b6204fc023022e106c576407d95d60b94579407580462d52032c06500e34954a56895680cb57c410f8723145500d602784772582109a000c035211a533c000922d00c9000603280011ea241bc0178ea5006a423484485d50bda532482780b929fa3f2a032c0011d4a0194038908880cb00047a88e73030a3a948378035211a177c032807504a609ac3068fcb2716260467a8d1307fd01d601a930f2119019601d80351da6423201ad3f300023d44271906f005e01d401a922d21121b0403e81090f7240f4395813100ca3f2c00591ae80eb41bc0008f5109c639cc03889dd21121f043a180751f962744b71904e80eb39cc4ee87bd0ffe207c3e087330bc600047a881851e7240f42ed84e304d6487c913811d00265204984904f01f20c74362831110ee25cc1ae85b30a7620143bf4001a7e64edc84680011ce641bc47f89dd00e21f04844874327ba413c4e8959b1f95000691690892be2413c03a92a504a609a47e5809f20de522441491b3021e000411d831d063e466c81e410fabe2413c03a92a504d23f2c9169089013e41bca4488310f7e5254845826f295a3b8a04fc3fb00eb57c4916908902664232038ce7320de01c47a8809f207a043c8278075068a4b4c7e587b90e561ef43ff85d507261b0c83d81892566143429b410f826e00fc8378607005201947e5800b0bf2043c18e91990222423204fc0711ea200fc8378e73068a1ee439587c10e861754014809f209e04ec84692a52a0a044c1298fcb009604d404180730d7a1c8cb1d413b9ea241bc1a287b90e561b043c0878f1f95044e827803f068a1ee439587c10e861edc3f78029254a541427b82531f964214025813527f24e8204fc0711ea241bc73983450f6e1fbc2ea86070052027c9698fcb02762f24089908d09ee421425293a120f61434959413b860a01d69db908c80e3051c09d814720de39cc1a287c10e861d642ea860700520554827809f03064b4ca8380731f9641ec006815925660b9c2e5830d211a418434594ad0de601c4ac8908709de01d20aad06f068a1f043a1860702aa41ec68f8fcb00161faa0aac3450f6e1c9c0aa83cf2109055630391fb2bda0c747e5800b2b4d04ee7a88e73030a04ec8468f51207a04ac83785d50b960694a568ee3023a08da09dcf51207a41bcadc8e7282670f9482786c30d1e181c085c6d3021504c6827868f0c0e0dda089c6c3058d0446347906f11fe01f436094e2821f338c1a240ff8bc617fc07f410b935e2f444ea83390e460b1460540eb93ee23ea05cc4a7263601f2058c8f9111623cc46588e111ee1a5410540a9942e2dbc2af8b9080f7)) (q (ReplayFast.packedGroup 6 0x191c23b92430ce631d4423883f0eca2084b1b8c65003e28ec2ba90f2803f01fc04080f927e601042c28101076e007c4808189026504c606d834b021a0ea43238081002a11dc0278569042214ac95f91ab034e1c1c0a995f518ee4c9416a40db821a020400a804108ee013c098813b133608bc49680db0cc2198c4c8895301c60aec120817f0cad036e4cc85690752490c06d89970d32269435d8656826304341d4864700fe020400a8477009e52a4498853f2a3e279c0988a6d248651f4423883f13c2079c8d087e1104258dc4e7858502020edc956801f0832240495a81431392057c23489ba8263198c20d895c821b02045a2807f01f2415c0278b2100fe02049f9801508ee048c0d1904880ff01fc19a8081002a11dc5928b1f160a5284a5a407f80e2013c00a810d0246008c03f86bd01f24fcc02080f11dd202ccb71815504ce1e3c127930f1d990436098804f01020e4401180f9002a04342bf9099010204c40868015056604ec037813882bb31ac295899e8273008c04080150566164407c93f30082563c5998abc821b04c409d81390b0a043209dc04f01020e4401180f9077a2204834410d8272020409880150cae00542ca802301f24fcc09d8abd00df0434037413b802a16540388d1d0432010408c4139809e02040988391004603e409c8569213104e60408c488263008c19a8081002a11dc42d94dd2262154c2ab813102720e6c440823d17da03640db4139866a11dc898804f027201a409b8cac82730cd423b885b0ad6155c07c81b10aa6537407588990272330c06c936b08d2299209cc0151975036604080d881d7020400a8477009e03aa098c0230102005423b804f07561914075c161035e34ec06cc76309620ee409d407f866a005403f81310046010404089230d661a3c1b3836b066a005423b804f01b203ac09c83a3079a1eac41083210dda059469c857514e21aec4c14139866a0104040892306d60d9c35980d901d6005462140eb88ee008ca6e8081002a59d206cc0230102005423b813901d6321c42d80d91a7904e6040801508ee013c6a08c8117e20e6c09b841b172d03ae040801508ee14bc011899f10b626e406cd32501b101fe040801508ee013c59081cb00fe0e1c5ab80eb169e537458840ebab3e1b9c1cf815c80ff020400a804f00fe03ac297809e8103087c0d081bf021a071c9f9804100ca1c2c38b89e9295a00ecad6820322ee04e4155926b010205e209cd2530b7a00ec12895b302720cac1c141bf837e058c1eb41cb802a04c20e4c3070f31071e2f1821f002a01049298a2a83430054020847881f34ee40e380b1126603e49f98015009e196c37a81a10e2243b20e3c1c7009e2abc4ea41c7809e5a8a0e1d42f108638920e0c8e3180d06c69f98553017506be0278b21035e0e8c930856d0ad2290a0d7c04f14ee06bc9cb8cfa834f013c656879100d1049623b87070cc604945b6419588ee085c0b4819512c5068e320845710b62c4a0c8c007020a415c0d380411cd6411c0e8819082ab427473c8fd302aa41da0bdc16915a25aea0b0c04f1a6904c602781a706fa04c206cc52327061a8a03cd069000a13b40d34063a1ea414c33590f6802f013cb0b401588ee1c8c0e38541002a2ddc2498c890cca005c02787152af1005e0278c931876268410781fd1a2d005639181c527e6005439181c70a82005c0e08a90802b018c39181c70a82005c0e08493009e51c431a9493002a03640d18d0b0afa150c7eb81c880c716a49f98723038e15040e08b68802f124c39181c70386010400b81c10b520264058871b0e2a05ec3598bdd2172103c1de81430036058413e940100c6592c216807882f7026435985c7013242e40588b0302f616241c681b1081a0a3a00bc71b0082070c04c872309260d9c24b80172ce107260278cad134a326461f820f10d21c5465841c38e36070a0e3c1c104420104b5f41c38e460daa0e0c0710382010412441c1808201c416c873b008201c49f98253021a0884391849304f65b9c01d81c108624ee492985cf0a8203c40e181c58e3627520e1ce6b20920b0482b41c1892601c4020827b2dce4fcc129872301e2026c11f93b924a625ec2e785bf1cd6412482b904b24220a320dcc9ef1a4e14ac6a041b797d625da0dac023164222ec16887230ab22b2a0d9c937042a21ca0d7c04f164229dc1d08c84835b2ef4468816916c106ae51d814d1779069e0f289a083471e2457c86350bd219643c4867b072d06864768af90f1218d46ce8933034216b408c821f0a8106863c48af90c6a06842f48e8483431e2457c878703421e24267839683430e5c57c871909220f9436e80f92b490456027809b16b5025650e809506a604520cec9650e4615820cdc343221e156a0cac569134106460c280f482fb053407a416b804619b45904159866a021207ec569117d00ce0718221093605ac01996c08163056433d8159012e17a49f981590e321c7c05880070cba18d406782ec8163056438981590cf64ae40ac860d009e199c12983350c7a4fcc0be8191032a0ef4440819b06c22e64000905b20ce3b74016844f016234dc07e419b8e320d9a0cac72102b106464e5815882fb1c7c0ac40fd9f8a09b407e4159ac2e05f40ac9233032203220acc1590cb50646267817d977205f20c6c0410239061e2fc931c82fb) (ReplayFast.packedGroup 6 0x2b9c34a810e80f7008402880710046495413480970076004c54a88bb0e1201e49a1933a80e34954134809700261c7475e8a9480a352b400980ed27e656047a693b9007657cc05d850b1915008600980cb002652b401d809701da4ee416e93f324aa494c2de802100a2075c7a68071013a02ec53e8c8a80e3004c9a6405185b256c4055802300e207340eb917700a201ec45d8c1f013e08fc19c807d114501ee011871d0e460ebc0ce802313fa08fc8b88ae7021e469c28484d106a6155443f405180462c84051809d2b820b44128889f15ce2e84195872300a22ff4565407180462c8405583bd018a2814391952d15960b44573856d0e3a043c1a981b2804301b4009c04f000a010403f809b00261b6c010811d00e21c5c03d93f324aa094c4bd808b814e02a482a90571cd625f4045402180261c5c0028041262e026c08e81fb2cbe080c11080710076004c003925324aa0b6408b87110b7e08fc12194f1277a4cdc8f78021013a491403f804f012a2a9c625817d2c7102ce03f80f1132902a6870816b2091004e0208005023a026c0fd80130082001447240a780464674590401381360104002821f027e004a04dc0050549025603f804f0336312a047c933070102061d080b3055101fe002801e80270104009407b800a178c929881280f3289c118406f803619fa034c267049d016e00d865a80af005408d401b80ae11dc00d871900d21c7c02d40698e3e02f402b405b87c6456202bc67b003f0054000401d833e306a00dd2b9003a17a4936801a803b19ec02780b10bd21c6497880970e42005402d89af10fa26346388a46803702c402b401580360054088401b819e48cc00ac723023d004e08e8005802a001400d80130fb50016388800480370014388806e8027007400280810082007c03480130e22248a009c01b002603e400a8041009e03d4169905700b619144a44069803e237400980f927e63a8400e80410e8d006e00e801b0026001407c93f308ee216c90091310aa61ebc381882300d234cc28591ed16d101a6002801508ee013c65680690cc604f4229401d800a1c4400e406f8036004c0028081002a013c00386490fba0254ab8806f2731007603c80150932006c009800501f24fcc3ed81672b4a496c322839b003a467c82b401da5ea4564b049687264a471c234801d0de628e203cc015003600140408477066a0d9c1b5801f08361f6c97a81672b4a496c8ac85c30c8a2b34a14839b026e02a2037c151012a0e8454b401b8102005400d8999003e06ac0278c7d161a004c07c8c530c8a3d6400a808100362c340278c7d18a6191400f88c5002603e446e8ee88037006c4d0800500de04a40378081003624fc027899b0c8a001407c8477000e051c4b3893f123623741d3856b01663ca40c78b8c80df020400d896700de007c46a406f810224fc027899b0c8a004c07c8f5880370014388801a803f001c002401b8102581a009c023010204540278b21013e005404d9673000a001c0f18ba1002614bc3888b1080270d2c566400580262e840098005010230ea002c005002607f2002c01f0026020400a8005070a0a5c22a806f0036030c0608a8314aa01fa00dc219002a0104ac7954725a2171c93f951b01ba229401f966c800b004c04080f927e60104078800520ae4124735807b208e00a42ec81a5043206441db81c302323b6c1b687c101c204d43a48ffd016e029c048904c800b02040028079076e065c038801a80ff197c198401b802a004c0408597008211dc027958f2a8e586c070808f00fe1a5c8588553003501fe07089a100fe154c00d852b1915023e6298cf3024605ea03fc0150102165c23b804f09020e4462c8c55024a489203cc013134203e400a8041009e41a4091852b00f2322c0b185c6800b004c4d0801f01024fcc02080f1077a290c047814d098a0014b71878f084501be0a58880803f01bc0098081002a11dc4d08bdb003e14845ec85630aa6149406c8bd680df020400a8477070d007e7458bb707462f7a009c08101f2013c03f801f022a15bc82b804f003e15bc040801502ea045403f80f927e6010423b801317862fc45f9897706aa0cfc54e8bab2a3e036c5b2866302d2062429581b7244a0e144408a9f047a01bc08040db81f2010407093292c8604c4077401381b6013c00f856f0102045403f80f9002a010423b80eb01c204341d194a9126214fc4b88bef2652004cb2181770263241408c410d803e020408a804f0ade036c07580f9002a01045de8bbf12ce04ec2b482192d7e05dc0e9909881d7020400a817508ee013c07880eb177a2efc5ac85690cc6054a075c3a3295206b206dc081002a007c0ba8115009e2c8456b8ae512722ba41a4861315a6198c20d8ac0803f0204088807f01f2043400f80db0c8e415a06dc01f021a01fc04080f9009e036c1c8905681b7007c00a8477009e036c6a0885b0372154c2ab80ea81b7043400f807f01f21e9a00fc10d0102005423b804f003e284406d834b066e0e6c0f2893513d627bc4c392610836065206dc0811422005423b804f072232045568c85133e084419c8c0101b614949128c7302ba4c9462840db809e3214331841b16e9007e0408015009e036c1a58131126214fc63e801f0cc6106c5b7401f81b60d2c0278081002a04c463e853f126201fca8f810d0752))) (q (q (ReplayFast.packedGroup 6 0xd200cc01d077e005c0098015000e0cd403f803900ca00f403589a1191e322410789290daa19843d487ab0ce20064410925f0746436c35f871b192901ae03f80170072019401e801d000e0cd423d89a3193a083c2ae86d511e22f1a032cca508f6325a01ec0170b1100e603a8012806b45b41e6401d8026001c032807f008230ec23d847f1879005e38a801380fe02f40028041023a038c02080052ad6001c032807f009e4bcc0098c91015601fc4d085a500f6290a009c0ab000e0194058807f0082013c241843d2526005c009803d0072030c21a8e930c8a007422580b4802f00142574013819a00140208076800f005c03f8005008202f4071956b109a01c40038013002e4684027807f25e612fc241864501022932009c01700fe0104002821f0e2e016c01a40078026020c02080050e1601ac10c800700fa268402d80e915dd01f60358219109a1c2c04180170082001403e80e30966547c3f4890080d701ac38580830e222752035c085008201ac041818913410216385888081074fcc04180130e1600540208005262e0414823808f1835020e426807f009e020c13580a9002a213412980411f86415c0598e6a8107004c041804f16422134385807f014e094c0208005011603a482383ad0746086451e408380fe013c0538ba680fb01fc0278b6280f706f45e2401d837a2f3200bd3f30082001408e807b002e013c011803b002a004c391822100fe0104002965f024248dc82a90472b82037c334905726b2041400e401780f60054110807f0082001402780f124421cec00b847f122e02a4735905704a63f24b59407b8e46071203ac04108fd01c6004802280db1a34b7b406b802a39b2021c71f0085016698790a0808701fc021800902b1010e02c8043001201fc3908aa511c2310c582898d00d6001c62480fd1875016638c805900fe26ac0048ab311e601ac036874d0eb62c7c03f88f3135601ac526938f179a062c1d381eb0281016630c807f2d5a0024ad28015015a456497a96a7264a496c1d3807102061d2c90a950900b101c6035821a8087002402183c70e320daa036c015149a2fe4648404380fe0214004c71f0e2600540218719078e2754306806f08ee002442d85530a3a4bd48ac8559024e016644389a8801301b400380090aa633240218719078e275400a804f11e6084c1e987ab1042331c58f83a3179a1a54376864719210026664806d00861c641e389d5002a013c479821307a61ec43a887ad0f2e331c5e6839f0d2a0c6c18a81470256002405581e900b2505c083405980861c641e389d5002a013c479821307a61eb43cd8cc703e2035c5bd82bb1a0208cc9bc8c068013010c38c83c713aa005402788f304260f4c3d88751198e21b4435825300b2040c965800901a2034c06a82bb1a020704394406d949a01b4389837b192101b60218719078e275400a804f11e6084c1e987b1179a0e749098c9080b3005402c4057841a2632021c71f0e421c64b3a40238086008c0898cac80871c6cb0e80238086015c00a80430046018e40a811a80473114020800522c226b40118063149e010cb6c81bd179d018e03f8041000a010c6628023197e086405e8b2727c6030c0608b2100c6064c0cb89f318560af436c8b7c80c7010c031405780ae1c740b340578086005406480430945014600284a28087324c3918c45135a008c65f8715199a1b5438d8ccb0aba2f3c34a935c804726b40218023198a54740788056804723d40368c450046333438a805080db1c5c10f8041000a056c590402391ea26b403f8023033200142478063843226b403f8041198a02f4593961b018603044c54051935a33142929429196d008e10780150db60f1c51783d10f621d94527802300ba32b40288cc502e62f3a02ec5730375014600a8023078e1b6c1d88043828a32dc38d85271995008e0558477149e324c057818d11e9008600980ca8023008c9f9801301da52b4b48801305ba4fcc92980212be2008c031925506be17049dc80ed295a004484f8e7720ea3d5c03695b903ae4104a1982fc8023004cb7c802124aa018c1af80232be2094c9dc82dd295a4fcc744801301da5604008805120f1004646f925504a6494c2e093f3277203b401d804300e2088c2fc801107b20fac1ee8dc10f7e1a54348876d0c7e3d6484c8ecd00ba2672008c0750021018e36d80230042237caf8925504a64ee416e94ad27e63a2400980ed00760ef477f81a51e9a010c036807100c6004483c80758dbe41ca038cfd31faa1b7c7e7406da13a427c36f909680c7088c1f587bf07b217e41ee8dc100a21a443b6863f010639e2028c0bf2b6e39ea021d5f30175008e0098ebd012e008446f925500260adc54a83630e460422010d2530b7e4fcc16e93b9002603b404b803b295a008407a805100462c84ac095f300c6186c03d807100fa4384874802f00861edc3eb87c300ea4064412806d05561c5c44f4075812e00ec00995d100ea021a03ec02302da437c25e90e680f743fc0b690fc80e31b6c00982dd27720084028809700462c84ac093f3007657cc30d806301da03d492985bf0dbe4384874802f00861edc3eb87c300da4064ae88079183e0c2c854406d804620949e482ab03690086009806d24aa008413492530b7e4ee404b803b295a004c028807100f6042cae882b705a2) (ReplayFast.packedGroup 5 0xf200cd3f3068e003483b8f591b7e1f043a18e7900321fac7e94019801e1a3c1338058802f4fcc006800f1cf2000400b8267003249547744019801e003473c93f30002005c034904304ce41dc7ac8db900b2000e0198002802f4fcc1a3800d0c0e41dc73c8fd30016576a009c12d0256424c8fd9042801f00347ac8e7920ae060c9f98001134100369f98f5920ee0034af89056801b138401791df04ee427405c83e51fa5001e916909c800341dc000803513022af45b4800d276e42844ee87b70f7a1ee439387ff0e56001c8498959011a13c4036900920d20e344b0800f2085001e003909d2dc6017c82b907d03121b1493a400780121b0402083cf1fa641f494884690a1a5bbc003400d89be131c8508ca7212500060048f5920ee13840c2800d00022604474803b249e01344d2801d26be120c00b400d80123d640c2907709c200a423b8023000a168c00c8013001a0fc43e087bd0e861ffc039853b04a61af430480e6801b41dc27081851b72003402380490b96069405782071dd200dc01d924f004206a40a4401380120d1c84e96e320ae41dc7ac818509c200a4026847700460dfc00280131fa64ce439182e912aa263400f873f01ae198c0b487550ea60c340ab404d8012000402a88e9090e121401d924f195a4d7c4f34043a13a41dc01480432142176c1f787c10e8601348408185280e3d649ee90568087013401496e320ae0624a0390810e721d0c2d787270f82101c3da850f1eb200c4849403d8122420c686907c805717e407980f701f6009402582231b720d1c83b83d9263a210c69b90810f6e46cca30823902de4d1c42088470f3600acb0a812f28d1002601e80092dc601ba01ec03d0013010c00491de8087002412440418d821e02019c02f0391007e10980568037006c38a805a8037006c0198051003d00f623b87190cce010c038836880731c6c002c00500c500d600280ec8067001440a401d800a221200cc00510f9005e00288828027001424e4007893e0016002804f004500160098019000e001432089a10e3632542968c8b028a0292003c017002601fc020847f00c90016009871b006a0064009800701620014352848f0afa00745c78033248e4b6401c85430d52269200ec01300320014352857d091e01fc23d801d000e0cd40278ca32d86593c64c4039803a00140098019091e5a84352857d0aa601fc020804f015600e41d280c680730054003833507a61eac41087b10eca010402792df0dda1c1c3478671013227ec02e86ac806b004c020847f0026007438d89a1041e0054003833500fe0104002804f19121984338925f07462a6404c868f08ce)) (q (ReplayFast.packedGroup 4 0xd1c01595da801f000c01a8ee9004a00fc006909d1b724fcc83b8001068e54ec3db87bd0f721f5c40f872b001e415c1328b4b263a4e9c3088fd30b6a16dc2fa85f320fa018400890a1002e410c684966d0026131404490090d36006407d82b100a61b5c14240199a12131411a885c802f004485093f30002003484e9077001e415c1328003006a3ba4012931d0b6e0c140a740138022428400180351dd200949f9800120ee003484e800f20ae099498e85b7007e342403c84c520d20c3c2a74011a76e000a007d3f3000241dc00180351dd2009401f800d213a003c85092a52a0a094c0c38fd2801f4fcc000800d213a41dca9d87b90e56000c3c0878f1fa50036007800d0001003e0048607001a5b8c82b837f1fa6096c021907d007203fa006d3d90007003c00196e32139000e9f9800d1cf2000400b93f3068e0034303907707b2003c7ac8e79004e36fc3db91b3003212dc001904300d23f4c00582230096061ca3094d500564e2c18e82ab01ae3ba40c080132b66011439280932011000e9f98347001a41dc7ac8dbf1cf2006485084b70f7a207c6dc800300660c2cb5a8ee9002241a200cd3f3068e003483b8f591b7e1edc393801707b2003c73c80270032094c072806702e201a477480552086089c095872509f20244804908327a2) (q (ReplayFast.packedGroup 2 0x1c5400a8009003655e4000400380120012000c0011cf20f947e980011cf24fcc00180351dd241dc01695f120ae002c05c800680174fcc83b8003098e137c849803121410006001800b07f6000c00585ed001e003484e800127de1b1c82b400b801e00340504001801a002c7e98003006a3ba484e90770002) (ReplayFast.packedGroup 0 0x150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29921 : (runProg 6 (evenMask 217) (s29921,get4 s29921 0) p29921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3732,(R Z7401 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R (R Z5074 u86 86) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),Z5607,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),Z6639,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4745 u76 76),(R Z7542 u88 88),(R Z190 u100 100)⟩,⟨Z1046,(R Z5201 u86 86),Z1046,Z1046⟩,⟨Z2039,Z5749,Z2039,Z2039⟩,⟨Z2912,Z6817,Z2912,Z2912⟩⟩,⟨⟨Z372,Z4878,Z7689,Z372⟩,⟨Z1289,(R Z5361 u86 86),Z1289,Z1289⟩,⟨(R Z2183 u108 108),Z5818,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3223,Z6982,Z3223,Z3223⟩⟩,⟨⟨Z576,(R Z4987 u76 76),Z576,Z576⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5477 u102 102),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2378,Z6099,Z2378,Z2378⟩,⟨Z3524,Z7122,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3769,Z7436,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z793 79),(R (R Z5106 u90 90) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1894,Z5659,Z1894,Z1894⟩,⟨(R Z2696 u100 100),Z6716,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4785 u86 86) u90 90),(R Z7566 u88 88),(R u65 Z233 65)⟩,⟨Z1090,(R (R Z5237 u36 36) u100 100),Z1090,Z1090⟩,⟨(R Z2081 u100 100),(R (R Z5765 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2990,Z6856,Z2990,Z2990⟩⟩,⟨⟨(R Z404 u88 88),(R Z4914 u76 76),Z7728,(R Z404 u88 88)⟩,⟨Z1364,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1364,Z1364⟩,⟨(R u44 Z2246 44),Z5848,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u128 (R u127 Z3299 127) 128),Z7014,(R u128 (R u127 Z3299 127) 128),(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6279,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3589,Z7156,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R Z7498 u88 88),(R u65 Z70 65)⟩,⟨Z949,Z5147,Z949,Z949⟩,⟨Z1930,(R (R Z5711 u36 36) u100 100),Z1930,Z1930⟩,⟨Z2767,Z6745,Z2767,Z2767⟩⟩,⟨⟨Z275,Z4810,Z7611,Z275⟩,⟨Z1184,(R (R Z5313 u86 86) u90 90),Z1184,Z1184⟩,⟨Z2134,(R (R Z5781 u36 36) u100 100),Z2134,Z2134⟩,⟨(R u44 Z3085 44),Z6899,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),Z7763,(R u65 Z450 65)⟩,⟨Z1401,(R Z5402 u86 86),Z1401,Z1401⟩,⟨Z2319,Z5870,Z2319,Z2319⟩,⟨Z3357,Z7070,Z3357,Z3357⟩⟩,⟨⟨Z703,(R (R Z5028 u76 76) u102 102),Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5540 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6447,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3641,(R Z7307 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R Z7515 u88 88),(R u65 Z130 65)⟩,⟨Z987,Z5166,Z987,Z987⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6781,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4849 u36 36) u100 100),Z7650,(R u79 Z334 79)⟩,⟨Z1200,(R (R Z5334 u86 86) u90 90),Z1200,Z1200⟩,⟨(R u44 Z2151 44),(R Z5799 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3195,(R Z6951 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z503,(R Z4964 u76 76),Z7828,Z503⟩,⟨Z1429,(R Z5427 u90 90),Z1429,Z1429⟩,⟨Z2358,Z6027,Z2358,Z2358⟩,⟨Z3454,Z7100,Z3454,Z3454⟩⟩,⟨⟨Z722,(R Z5047 u76 76),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5563 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6555,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3686,Z7344,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3745,(R Z7409 u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z761 15),(R Z5081 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1791,(R (R Z5614 u36 36) u100 100),Z1791,Z1791⟩,⟨Z2665,Z6659,Z2665,Z2665⟩⟩,⟨⟨Z194,Z4753,(R Z7549 u88 88),Z194⟩,⟨Z1064,Z5211,Z1064,Z1064⟩,⟨Z2050,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2050,Z2050⟩,⟨(R u113 Z2946 113),Z6829,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z379,Z4891,Z7695,Z379⟩,⟨Z1295,(R Z5365 u86 86),Z1295,Z1295⟩,⟨Z2187,Z5824,Z2187,Z2187⟩,⟨(R u63 Z3239 63),Z6989,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4991 u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1502,Z5484,Z1502,Z1502⟩,⟨Z2386,Z6125,Z2386,Z2386⟩,⟨Z3546,Z7127,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,Z7443,(R u1 Z39 1)⟩,⟨(R u82 Z906 82),(R Z5114 u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1912,(R (R Z5665 u36 36) u100 100),Z1912,Z1912⟩,⟨Z2700,Z6721,Z2700,Z2700⟩⟩,⟨⟨Z244,(R (R Z4790 u86 86) u102 102),Z7576,Z244⟩,⟨(R Z1102 u18 18),Z5265,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2105,(R (R Z5769 u36 36) u100 100),Z2105,Z2105⟩,⟨Z2997,Z6867,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4921 u76 76) u86 86),Z7741,(R u1 Z411 1)⟩,⟨Z1375,(R (R Z5383 u86 86) u102 102),Z1375,Z1375⟩,⟨(R u44 Z2254 44),Z5853,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3319,Z7032,Z3319,Z3319⟩⟩,⟨⟨Z677,(R (R (R Z5016 u36 36) u76 76) u100 100),Z677,Z677⟩,⟨Z1518,(R Z5519 u90 90),Z1518,Z1518⟩,⟨(R u128 Z2494 128),Z6343,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3614,Z7161,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R Z7502 u88 88),(R u1 Z90 1)⟩,⟨(R Z964 u81 81),(R (R Z5151 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1934,(R (R Z5716 u36 36) u100 100),Z1934,Z1934⟩,⟨Z2774,(R Z6765 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4815 u90 90),Z7631,(R (R Z296 u86 86) u102 102)⟩,⟨Z1188,(R Z5320 u86 86),Z1188,Z1188⟩,⟨(R u44 Z2139 44),(R (R Z5785 u36 36) u100 100),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3093 u64 64),Z6921,(R Z3093 u64 64),(R Z3093 u64 64)⟩⟩,⟨⟨Z460,(R (R Z4948 u76 76) u86 86),Z7767,Z460⟩,⟨Z1405,(R Z5408 u86 86),Z1405,Z1405⟩,⟨(R (R Z2342 u111 111) u125 125),Z5959,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3380,(R Z7083 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z708,(R Z5032 u76 76),Z708,Z708⟩,⟨Z1617,(R (R (R Z5544 u36 36) u90 90) u100 100),Z1617,Z1617⟩,⟨(R u113 Z2534 113),Z6479,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3647,(R Z7311 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z149,Z3881,(R Z7520 u88 88),Z149⟩,⟨(R u82 Z999 82),Z5174,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2004,Z5736,Z2004,Z2004⟩,⟨Z2871,(R Z6793 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z343 79),Z4857,Z7665,(R u79 Z343 79)⟩,⟨Z1205,(R (R Z5339 u86 86) u90 90),Z1205,Z1205⟩,⟨Z2155,(R Z5803 u102 102),Z2155,Z2155⟩,⟨(R Z3200 u64 64),(R Z6957 u88 88),(R Z3200 u64 64),(R Z3200 u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z7851,(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5451,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2362,(R Z6047 u88 88),Z2362,Z2362⟩,⟨Z3460,Z7109,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z730 15),(R Z5052 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1712,(R Z5573 u90 90),Z1712,Z1712⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6567,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3692,Z7351,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7422,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z5088 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1813 u100 100),Z5625,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2672 u36 36),Z6691,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z4765,(R Z7554 u88 88),(R u1 Z201 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5220,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2064,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2064,Z2064⟩,⟨Z2966,Z6837,Z2966,Z2966⟩⟩,⟨⟨Z390,Z4901,Z7708,Z390⟩,⟨Z1304,(R Z5371 u86 86),Z1304,Z1304⟩,⟨Z2230,Z5829,Z2230,Z2230⟩,⟨(R u128 (R u127 Z3291 127) 128),Z6994,(R u128 (R u127 Z3291 127) 128),(R u128 (R u127 Z3291 127) 128)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5004 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z5499,Z1506,Z1506⟩,⟨(R Z2395 u102 102),Z6139,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3557,Z7134,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,Z7452,(R u65 Z62 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5134,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1920 u102 102),Z5694,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2707 49),Z6729,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z263,(R Z4797 u86 86),Z7588,Z263⟩,⟨Z1154,(R (R Z5270 u36 36) u100 100),Z1154,Z1154⟩,⟨Z2110,(R (R Z5773 u36 36) u100 100),Z2110,Z2110⟩,⟨(R Z3013 u90 90),Z6881,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4933 u76 76),Z7747,(R u1 Z426 1)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z5388 u86 86) u102 102),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5859,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3325,Z7056,Z3325,Z3325⟩⟩,⟨⟨Z690,(R (R (R Z5020 u36 36) u76 76) u100 100),Z690,Z690⟩,⟨Z1530,(R Z5525 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2510 49),(R Z6375 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3618,Z7169,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R Z7506 u88 88),(R u65 Z115 65)⟩,⟨(R Z969 u81 81),(R (R Z5155 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1938,(R Z5720 u102 102),Z1938,Z1938⟩,⟨Z2778,Z6769,Z2778,Z2778⟩⟩,⟨⟨Z300,(R Z4822 u90 90),Z7640,Z300⟩,⟨Z1192,(R Z5326 u86 86),Z1192,Z1192⟩,⟨Z2143,(R Z5789 u102 102),Z2143,Z2143⟩,⟨(R u128 Z3115 128),Z6934,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨Z475,(R (R Z4952 u76 76) u90 90),Z7801,Z475⟩,⟨Z1409,(R Z5414 u86 86),Z1409,Z1409⟩,⟨(R (R Z2347 u111 111) u125 125),Z5991,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3397,(R Z7088 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z714,(R Z5039 u76 76),Z714,Z714⟩,⟨(R Z1630 u64 64),(R (R (R Z5549 u36 36) u90 90) u100 100),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2542 49),Z6503,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3663,(R Z7317 u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4734 u76 76),(R Z7525 u88 88),(R Z164 u36 36)⟩,⟨Z1006,Z5187,Z1006,Z1006⟩,⟨(R (R Z2027 u111 111) u119 119),Z5741,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R Z2881 u64 64),(R Z6798 u88 88),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z353,(R (R Z4863 u36 36) u100 100),Z7672,Z353⟩,⟨Z1260,(R Z5345 u86 86),Z1260,Z1260⟩,⟨Z2169,(R Z5807 u102 102),Z2169,Z2169⟩,⟨(R u128 Z3215 128),Z6971,(R u128 Z3215 128),(R u128 Z3215 128)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4975 u76 76) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5461,Z1470,Z1470⟩,⟨Z2366,Z6063,Z2366,Z2366⟩,⟨Z3498,Z7114,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z735 15),(R Z5056 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),(R Z5583 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2594,Z6599,Z2594,Z2594⟩,⟨Z3699,Z7361,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7432,(R u65 Z23 65)⟩,⟨(R u79 Z786 79),Z5099,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5650,Z1871,Z1871⟩,⟨Z2688,Z6707,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z225 65),Z4773,(R Z7562 u88 88),(R u65 Z225 65)⟩,⟨Z1080,(R Z5231 u90 90),Z1080,Z1080⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5761 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2984,Z6844,Z2984,Z2984⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4907 u76 76) u90 90),Z7715,(R Z400 u88 88)⟩,⟨(R Z1313 u18 18),(R (R (R Z5375 u36 36) u86 86) u100 100),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),Z5835,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,⟨(R u128 (R u127 Z3295 127) 128),Z7000,(R u128 (R u127 Z3295 127) 128),(R u128 (R u127 Z3295 127) 128)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5008 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,Z5506,Z1510,Z1510⟩,⟨(R Z2400 u102 102),Z6159,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3572,Z7149,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R Z7490 u88 88),(R u65 Z66 65)⟩,⟨Z940,Z5141,Z940,Z940⟩,⟨Z1926,Z5707,Z1926,Z1926⟩,⟨(R u113 Z2745 113),Z6737,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z270,Z4801,Z7593,Z270⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z5282 u102 102),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z2121,(R (R Z5777 u36 36) u100 100),Z2121,Z2121⟩,⟨(R Z3017 u90 90),Z6889,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4938 u76 76) u86 86) u90 90),Z7755,(R u65 Z441 65)⟩,⟨Z1397,(R Z5398 u86 86),Z1397,Z1397⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5863,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3351,Z7062,Z3351,Z3351⟩⟩,⟨⟨Z695,(R (R Z5024 u76 76) u102 102),Z695,Z695⟩,⟨(R Z1549 u90 90),(R Z5534 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2518 49),(R Z6393 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3633,(R Z7293 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R Z7511 u88 88),(R u65 Z126 65)⟩,⟨Z977,(R Z5161 u102 102),Z977,Z977⟩,⟨Z1942,(R Z5724 u102 102),Z1942,Z1942⟩,⟨(R (R Z2802 u86 86) u102 102),Z6776,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z4835,Z7645,(R u15 Z309 15)⟩,⟨Z1196,(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),Z1196,Z1196⟩,⟨(R u44 Z2147 44),(R Z5795 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3140 63),Z6944,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z483,(R Z4959 u76 76),Z7813,Z483⟩,⟨Z1413,(R Z5420 u90 90),Z1413,Z1413⟩,⟨Z2351,Z6007,Z2351,Z2351⟩,⟨Z3420,(R Z7093 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z718,(R Z5043 u76 76),Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5554 u90 90) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6535,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3670,Z7329,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z173,(R Z4738 u76 76),(R Z7530 u88 88),Z173⟩,⟨Z1016,(R (R Z5194 u86 86) u90 90),Z1016,Z1016⟩,⟨Z2032,Z5745,Z2032,Z2032⟩,⟨Z2897,(R Z6804 u88 88),Z2897,Z2897⟩⟩,⟨⟨Z365,(R (R Z4867 u36 36) u100 100),Z7684,Z365⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5353 u36 36) u86 86) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2179,(R Z5814 u102 102),Z2179,Z2179⟩,⟨(R u128 Z3219 128),Z6978,(R u128 Z3219 128),(R u128 Z3219 128)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4980 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R (R Z5466 u36 36) u100 100),Z1490,Z1490⟩,⟨Z2370,Z6079,Z2370,Z2370⟩,⟨Z3506,Z7118,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z743 79),Z5061,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5601,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2598 49),Z6619,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3725,Z7395,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R Z7404 u88 88),(R u1 Z4 1)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5077 u86 86),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1787 u36 36),(R (R (R Z5608 u36 36) u100 100) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),Z6643,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4747 u76 76),(R Z7544 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1048,(R Z5205 u86 86),Z1048,Z1048⟩,⟨Z2044,Z5750,Z2044,Z2044⟩,⟨(R u49 Z2920 49),Z6822,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z376,Z4883,Z7690,Z376⟩,⟨Z1291,(R Z5362 u86 86),Z1291,Z1291⟩,⟨(R Z2184 u108 108),Z5819,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3228 u125 125),Z6983,(R Z3228 u125 125),(R Z3228 u125 125)⟩⟩,⟨⟨Z579,(R Z4988 u76 76),Z579,Z579⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5478 u102 102),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2380,Z6107,Z2380,Z2380⟩,⟨Z3525,Z7124,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3771,Z7440,Z35⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5108 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,Z5660,Z1896,Z1896⟩,⟨(R Z2697 u100 100),(R Z6717 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4786 u86 86),Z7567,(R u65 Z237 65)⟩,⟨Z1091,Z5245,Z1091,Z1091⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5766 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2991,Z6860,Z2991,Z2991⟩⟩,⟨⟨(R Z405 u88 88),(R Z4917 u76 76),Z7730,(R Z405 u88 88)⟩,⟨Z1366,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1366,Z1366⟩,⟨(R u44 Z2248 44),Z5849,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u128 (R u127 Z3300 127) 128),Z7015,(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1515,(R Z5514 u90 90),Z1515,Z1515⟩,⟨Z2454,Z6291,Z2454,Z2454⟩,⟨Z3591,Z7157,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3829,(R Z7499 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z951,(R (R (R Z5148 u36 36) u100 100) u102 102),Z951,Z951⟩,⟨Z1931,(R (R Z5713 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2768,Z6746,Z2768,Z2768⟩⟩,⟨⟨Z284,Z4811,Z7617,Z284⟩,⟨Z1185,(R Z5316 u86 86),Z1185,Z1185⟩,⟨Z2135,(R (R Z5782 u36 36) u100 100),Z2135,Z2135⟩,⟨Z3086,Z6900,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4943 u76 76) u86 86) u102 102),Z7764,(R u65 Z452 65)⟩,⟨Z1402,(R Z5404 u86 86),Z1402,Z1402⟩,⟨Z2326,Z5871,Z2326,Z2326⟩,⟨Z3359,Z7071,Z3359,Z3359⟩⟩,⟨⟨Z704,(R Z5029 u76 76),Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5541 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6455,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3642,(R Z7308 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z139,Z3878,(R Z7516 u88 88),Z139⟩,⟨Z989,Z5167,Z989,Z989⟩,⟨Z1978,Z5732,Z1978,Z1978⟩,⟨(R u63 Z2815 63),Z6782,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4852,Z7651,(R u79 Z335 79)⟩,⟨Z1201,(R (R Z5335 u86 86) u90 90),Z1201,Z1201⟩,⟨(R u44 Z2152 44),(R Z5800 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3196,(R Z6952 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4965 u76 76),Z7839,(R (R Z506 u76 76) u90 90)⟩,⟨Z1438,(R Z5428 u90 90),Z1438,Z1438⟩,⟨Z2359,Z6031,Z2359,Z2359⟩,⟨Z3455,Z7106,Z3455,Z3455⟩⟩,⟨⟨Z723,(R Z5049 u76 76),Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5568 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6557,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3689,Z7346,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3746,(R Z7410 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),(R Z5084 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,(R (R Z5615 u36 36) u100 100),Z1808,Z1808⟩,⟨Z2669,Z6663,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4758 u36 36) u100 100),(R Z7550 u88 88),(R u1 Z195 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5212 u36 36) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2051 u36 36),(R (R (R Z5754 u36 36) u100 100) u102 102),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2947 113),Z6832,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z380,Z4892,Z7696,Z380⟩,⟨Z1298,(R Z5366 u86 86),Z1298,Z1298⟩,⟨(R Z2188 u108 108),Z5825,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3242 63),Z6990,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z586,(R Z5001 u76 76),Z586,Z586⟩,⟨Z1503,Z5486,Z1503,Z1503⟩,⟨Z2387,Z6127,Z2387,Z2387⟩,⟨Z3547,Z7129,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7445,(R u1 Z40 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),Z5127,(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z1913,(R (R Z5669 u36 36) u100 100),Z1913,Z1913⟩,⟨(R u49 Z2701 49),Z6723,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z247,(R Z4792 u86 86),Z7577,Z247⟩,⟨Z1129,Z5266,Z1129,Z1129⟩,⟨Z2107,(R (R Z5770 u36 36) u100 100),Z2107,Z2107⟩,⟨Z3003,Z6873,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z414 1),(R Z4924 u76 76),Z7744,(R u1 Z414 1)⟩,⟨Z1381,(R (R Z5384 u86 86) u102 102),Z1381,Z1381⟩,⟨(R u44 Z2255 44),Z5855,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3320,Z7034,Z3320,Z3320⟩⟩,⟨⟨Z682,(R (R (R Z5017 u36 36) u76 76) u100 100),Z682,Z682⟩,⟨Z1519,(R Z5520 u90 90),Z1519,Z1519⟩,⟨Z2495,Z6347,Z2495,Z2495⟩,⟨Z3615,Z7162,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R Z7503 u88 88),(R u1 Z91 1)⟩,⟨(R Z965 u81 81),(R (R Z5152 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1935,(R Z5717 u102 102),Z1935,Z1935⟩,⟨Z2775,Z6766,Z2775,Z2775⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z4816 u36 36) u90 90) u100 100),Z7632,(R (R Z297 u86 86) u102 102)⟩,⟨Z1189,(R Z5323 u86 86),Z1189,Z1189⟩,⟨(R u44 Z2140 44),(R (R Z5786 u36 36) u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u128 Z3108 128),Z6929,(R u128 Z3108 128),(R u128 Z3108 128)⟩⟩,⟨⟨Z465,(R (R Z4949 u76 76) u86 86),Z7768,Z465⟩,⟨Z1406,(R Z5411 u86 86),Z1406,Z1406⟩,⟨(R Z2343 u111 111),Z5967,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3393,(R Z7084 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z709,(R Z5033 u76 76),Z709,Z709⟩,⟨Z1627,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1627,Z1627⟩,⟨(R u113 Z2537 113),Z6487,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3649,(R Z7313 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4573 u36 36) u100 100),(R Z7521 u88 88),Z158⟩,⟨(R u82 Z1000 82),Z5175,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2007,Z5737,Z2007,Z2007⟩,⟨Z2872,(R Z6794 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4859 u36 36) u100 100) u102 102),Z7669,(R u79 Z344 79)⟩,⟨Z1235,(R Z5341 u86 86),Z1235,Z1235⟩,⟨Z2156,(R Z5804 u102 102),Z2156,Z2156⟩,⟨(R Z3201 u64 64),(R Z6958 u88 88),(R Z3201 u64 64),(R Z3201 u64 64)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4970 u76 76) u90 90) u102 102),Z7852,(R Z510 u90 90)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5454 u36 36) u100 100),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2363,Z6051,Z2363,Z2363⟩,⟨Z3463,Z7110,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z731 15),(R Z5053 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1733 u36 36),(R Z5576 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2575 113),Z6571,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3694,Z7356,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7423,(R u65 Z19 65)⟩,⟨(R u15 Z766 15),Z5090,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1814 u100 100),Z5635,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2673 u36 36),Z6695,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4768 u86 86),(R Z7555 u88 88),(R u1 Z211 1)⟩,⟨(R Z1075 u81 81),Z5221,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2065,(R (R (R Z5758 u36 36) u100 100) u102 102),Z2065,Z2065⟩,⟨Z2977,Z6840,Z2977,Z2977⟩⟩,⟨⟨Z392,Z4902,Z7709,Z392⟩,⟨Z1307,(R Z5372 u86 86),Z1307,Z1307⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),Z5830,(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,⟨(R u128 (R u127 Z3292 127) 128),Z6997,(R u128 (R u127 Z3292 127) 128),(R u128 (R u127 Z3292 127) 128)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5005 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,Z5503,Z1507,Z1507⟩,⟨(R Z2396 u102 102),Z6143,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3563,Z7135,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,Z7486,(R u65 Z63 65)⟩,⟨Z917,Z5135,Z917,Z917⟩,⟨(R Z1922 u102 102),Z5697,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),Z6732,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z267,(R Z4798 u86 86),Z7589,Z267⟩,⟨Z1167,(R (R Z5273 u36 36) u100 100),Z1167,Z1167⟩,⟨Z2112,(R (R Z5774 u36 36) u100 100),Z2112,Z2112⟩,⟨(R Z3014 u90 90),Z6882,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4935 u76 76),Z7750,(R u65 Z434 65)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z5389 u86 86) u102 102),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5860,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3326,Z7057,Z3326,Z3326⟩⟩,⟨⟨Z691,(R (R Z5021 u76 76) u102 102),Z691,Z691⟩,⟨Z1536,(R Z5529 u90 90),Z1536,Z1536⟩,⟨(R u49 Z2511 49),(R Z6379 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3619,Z7170,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R Z7508 u88 88),(R u65 Z116 65)⟩,⟨Z970,(R (R Z5156 u36 36) u100 100),Z970,Z970⟩,⟨Z1939,(R Z5721 u102 102),Z1939,Z1939⟩,⟨Z2779,Z6771,Z2779,Z2779⟩⟩,⟨⟨(R u15 Z302 15),(R Z4823 u90 90),Z7641,(R u15 Z302 15)⟩,⟨Z1193,(R (R Z5327 u86 86) u90 90),Z1193,Z1193⟩,⟨Z2144,(R Z5790 u102 102),Z2144,Z2144⟩,⟨(R (R Z3121 u108 108) u123 123),Z6935,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z478,(R Z4955 u76 76),Z7802,Z478⟩,⟨Z1410,(R Z5415 u86 86),Z1410,Z1410⟩,⟨Z2348,Z5995,Z2348,Z2348⟩,⟨Z3399,(R Z7089 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z715,(R Z5040 u76 76),Z715,Z715⟩,⟨(R Z1631 u64 64),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2543 49),Z6507,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3665,(R Z7318 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4735 u76 76) u86 86),(R Z7527 u88 88),(R Z165 u36 36)⟩,⟨(R u82 Z1010 82),Z5188,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R Z2028 u111 111) u119 119),Z5742,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R Z2883 u64 64),(R Z6799 u88 88),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z354,(R (R Z4864 u36 36) u100 100),Z7677,Z354⟩,⟨Z1261,(R Z5349 u86 86),Z1261,Z1261⟩,⟨Z2170,(R Z5811 u102 102),Z2170,Z2170⟩,⟨(R u128 Z3216 128),Z6972,(R u128 Z3216 128),(R u128 Z3216 128)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4976 u76 76) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5462,Z1471,Z1471⟩,⟨Z2367,Z6067,Z2367,Z2367⟩,⟨Z3500,Z7115,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z739 15),(R Z5057 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1737,(R Z5585 u90 90),Z1737,Z1737⟩,⟨(R u49 Z2595 49),Z6603,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3701,Z7374,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,Z7433,(R u65 Z24 65)⟩,⟨(R u79 Z787 79),Z5100,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1873,(R (R Z5653 u36 36) u100 100),Z1873,Z1873⟩,⟨Z2691,Z6711,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4774 u36 36) u100 100),(R Z7563 u88 88),(R u65 Z226 65)⟩,⟨Z1084,(R Z5232 u90 90),Z1084,Z1084⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5762 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2986,Z6845,Z2986,Z2986⟩⟩,⟨⟨Z401,(R Z4910 u76 76),Z7716,Z401⟩,⟨(R Z1314 u18 18),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2241 u111 111) u123 123),Z5839,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u128 (R u127 Z3296 127) 128),Z7009,(R u128 (R u127 Z3296 127) 128),(R u128 (R u127 Z3296 127) 128)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5009 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1511,Z5507,Z1511,Z1511⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6163,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3575,Z7150,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3823,(R Z7491 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨Z941,Z5144,Z941,Z941⟩,⟨Z1927,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1927,Z1927⟩,⟨(R (R Z2750 u119 119) u125 125),Z6738,(R (R Z2750 u119 119) u125 125),(R (R Z2750 u119 119) u125 125)⟩⟩,⟨⟨Z271,Z4802,Z7594,Z271⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z5307,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z2122,(R (R Z5778 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u63 Z3025 63),Z6890,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4939 u76 76) u86 86),Z7756,(R u65 Z446 65)⟩,⟨Z1398,(R Z5399 u86 86),Z1398,Z1398⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5867,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3352,Z7065,Z3352,Z3352⟩⟩,⟨⟨Z696,(R (R Z5025 u76 76) u102 102),Z696,Z696⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5535 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2524 49),(R Z6399 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,Z7296,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R Z7512 u88 88),(R u65 Z127 65)⟩,⟨Z978,(R Z5163 u102 102),Z978,Z978⟩,⟨Z1943,Z5726,Z1943,Z1943⟩,⟨(R (R Z2803 u86 86) u102 102),Z6777,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z4836,Z7646,(R u15 Z320 15)⟩,⟨Z1197,(R (R (R Z5331 u86 86) u90 90) u102 102),Z1197,Z1197⟩,⟨(R u44 Z2148 44),(R Z5796 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3177,(R Z6947 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z484,(R Z4960 u76 76),Z7815,Z484⟩,⟨Z1414,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1414,Z1414⟩,⟨Z2352,Z6015,Z2352,Z2352⟩,⟨Z3434,(R Z7094 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z719,(R Z5044 u76 76),Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5555 u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6539,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3675,Z7331,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z179,(R Z4740 u76 76),(R Z7532 u88 88),Z179⟩,⟨(R Z1021 u88 88),(R Z5196 u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2033,Z5746,Z2033,Z2033⟩,⟨(R u128 Z2899 128),(R Z6805 u88 88),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z366,(R Z4869 u102 102),Z7685,Z366⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5354 u86 86) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2180,(R Z5815 u102 102),Z2180,Z2180⟩,⟨Z3220,Z6979,Z3220,Z3220⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4981 u36 36) u76 76) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1494 u95 95),(R (R Z5469 u36 36) u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2371,Z6087,Z2371,Z2371⟩,⟨Z3517,Z7119,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5063 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u100 100),Z5604,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2609 49),Z6623,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3726,Z7396,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R Z7407 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),(R (R Z5610 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2645 u119 119) u123 123),Z6647,(R (R Z2645 u119 119) u123 123),(R (R Z2645 u119 119) u123 123)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4748 u76 76),(R Z7546 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1049,(R Z5206 u86 86),Z1049,Z1049⟩,⟨Z2045,Z5751,Z2045,Z2045⟩,⟨(R u49 Z2921 49),Z6826,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z377,Z4886,Z7693,Z377⟩,⟨Z1292,(R (R (R Z5363 u36 36) u86 86) u100 100),Z1292,Z1292⟩,⟨(R Z2185 u108 108),Z5820,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3237 63),Z6984,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4989 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1500,(R Z5479 u102 102),Z1500,Z1500⟩,⟨Z2381,Z6119,Z2381,Z2381⟩,⟨Z3531,Z7125,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,Z7441,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5111 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z5661,Z1897,Z1897⟩,⟨(R Z2698 u100 100),Z6719,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4788 u86 86),Z7568,(R u65 Z238 65)⟩,⟨Z1092,(R (R Z5258 u36 36) u100 100),Z1092,Z1092⟩,⟨Z2086,(R (R Z5767 u36 36) u100 100),Z2086,Z2086⟩,⟨Z2992,Z6861,Z2992,Z2992⟩⟩,⟨⟨Z406,(R Z4918 u76 76),Z7732,Z406⟩,⟨Z1369,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1369,Z1369⟩,⟨(R u44 Z2249 44),Z5850,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3317,Z7018,Z3317,Z3317⟩⟩,⟨⟨Z671,(R (R (R Z5014 u36 36) u76 76) u100 100),Z671,Z671⟩,⟨Z1516,(R Z5517 u90 90),Z1516,Z1516⟩,⟨(R u44 Z2465 44),Z6311,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3595,Z7159,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7500 u88 88),Z88⟩,⟨Z952,(R (R Z5149 u36 36) u100 100),Z952,Z952⟩,⟨Z1932,(R (R Z5714 u36 36) u100 100),Z1932,Z1932⟩,⟨Z2769,Z6747,Z2769,Z2769⟩⟩,⟨⟨(R Z294 u86 86),Z4812,Z7628,(R Z294 u86 86)⟩,⟨Z1186,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1186,Z1186⟩,⟨Z2136,(R (R Z5783 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u44 Z3087 44),Z6917,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z455,(R (R Z4945 u76 76) u86 86),Z7765,Z455⟩,⟨Z1403,(R Z5406 u86 86),Z1403,Z1403⟩,⟨Z2328,Z5872,Z2328,Z2328⟩,⟨Z3372,Z7072,Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z5030 u76 76),Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6463,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3644,(R Z7309 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7518 u88 88),Z141⟩,⟨Z990,Z5171,Z990,Z990⟩,⟨Z2001,Z5734,Z2001,Z2001⟩,⟨(R u63 Z2826 63),Z6790,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4855,Z7663,(R u79 Z340 79)⟩,⟨Z1202,(R (R Z5336 u86 86) u90 90),Z1202,Z1202⟩,⟨Z2153,(R Z5801 u102 102),Z2153,Z2153⟩,⟨Z3197,(R Z6955 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4966 u76 76) u90 90),Z7841,(R Z507 u76 76)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5430 u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2360,Z6039,Z2360,Z2360⟩,⟨Z3456,Z7107,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z726 15),(R Z5050 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5569 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),Z6559,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3690,Z7349,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3747,Z7413,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z5085 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1809,(R Z5623 u102 102),Z1809,Z1809⟩,⟨(R Z2670 u36 36),Z6667,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z199 1),Z4761,(R Z7551 u88 88),(R u1 Z199 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5218,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2052 u36 36),(R (R (R Z5755 u36 36) u100 100) u102 102),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2958 113),Z6835,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z383,Z4893,Z7703,Z383⟩,⟨Z1300,(R Z5369 u86 86),Z1300,Z1300⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,⟨(R u63 Z3244 63),Z6991,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z5495,Z1504,Z1504⟩,⟨Z2390,Z6131,Z2390,Z2390⟩,⟨Z3553,Z7131,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,Z7450,(R u1 Z42 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R Z5128 u36 36) u100 100),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z1918 u102 102),(R (R Z5671 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2705 49),Z6727,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z261,(R Z4795 u86 86),Z7581,Z261⟩,⟨Z1130,Z5267,Z1130,Z1130⟩,⟨Z2108,(R (R Z5771 u36 36) u100 100),Z2108,Z2108⟩,⟨Z3005,Z6878,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z415 1),(R Z4926 u76 76),Z7745,(R u1 Z415 1)⟩,⟨(R Z1388 u95 95),(R (R Z5386 u86 86) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u44 Z2258 44),Z5857,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3323,Z7036,Z3323,Z3323⟩⟩,⟨⟨Z688,(R (R (R Z5018 u36 36) u76 76) u100 100),Z688,Z688⟩,⟨Z1520,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1520,Z1520⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z6363 u88 88),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3616,Z7167,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R Z7504 u88 88),(R u1 Z92 1)⟩,⟨(R Z966 u81 81),(R (R Z5153 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1936,(R Z5718 u102 102),Z1936,Z1936⟩,⟨Z2776,Z6767,Z2776,Z2776⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4817 u90 90) u102 102),Z7636,(R (R Z298 u86 86) u102 102)⟩,⟨Z1190,(R Z5324 u86 86),Z1190,Z1190⟩,⟨Z2141,(R (R Z5787 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u128 Z3110 128),Z6930,(R u128 Z3110 128),(R u128 Z3110 128)⟩⟩,⟨⟨Z471,(R (R Z4950 u76 76) u86 86),Z7799,Z471⟩,⟨Z1407,(R Z5412 u86 86),Z1407,Z1407⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z5975 u88 88),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3394,(R Z7085 u88 88),Z3394,Z3394⟩⟩,⟨⟨Z711,(R Z5037 u76 76),Z711,Z711⟩,⟨(R Z1628 u64 64),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6491,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3651,(R Z7314 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4575 u36 36) u100 100),(R Z7523 u88 88),Z162⟩,⟨Z1004,Z5177,Z1004,Z1004⟩,⟨Z2016,Z5739,Z2016,Z2016⟩,⟨Z2875,(R Z6795 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4860 u36 36) u100 100),Z7670,(R u79 Z346 79)⟩,⟨Z1236,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1236,Z1236⟩,⟨Z2167,(R Z5805 u102 102),Z2167,Z2167⟩,⟨(R Z3203 u64 64),Z6959,(R Z3203 u64 64),(R Z3203 u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4972 u76 76) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1447,(R Z5455 u102 102),Z1447,Z1447⟩,⟨Z2364,Z6055,Z2364,Z2364⟩,⟨Z3464,Z7111,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z732 15),(R Z5054 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1734 u36 36),(R Z5580 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6587,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3696,Z7359,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7424,(R u65 Z20 65)⟩,⟨(R u15 Z767 15),(R Z5093 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),Z5636,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,Z6699,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z213 1),Z4769,(R Z7556 u88 88),(R u1 Z213 1)⟩,⟨Z1078,(R Z5223 u90 90),Z1078,Z1078⟩,⟨Z2066,(R (R (R Z5759 u36 36) u100 100) u102 102),Z2066,Z2066⟩,⟨Z2978,Z6841,Z2978,Z2978⟩⟩,⟨⟨Z394,(R (R Z4905 u76 76) u86 86),Z7710,Z394⟩,⟨(R Z1310 u18 18),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2237 u108 108) u111 111),Z5831,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u128 (R u127 Z3293 127) 128),Z6998,(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5006 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,Z5504,Z1508,Z1508⟩,⟨(R Z2398 u102 102),Z6147,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3564,Z7136,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3813,Z7488,(R u82 (R u65 Z64 65) 82)⟩,⟨Z938,(R (R Z5138 u36 36) u100 100),Z938,Z938⟩,⟨Z1923,Z5698,Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R Z6734 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z268,(R Z4799 u90 90),Z7590,Z268⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5274 u36 36) u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2113,(R (R Z5775 u36 36) u100 100),Z2113,Z2113⟩,⟨(R Z3015 u90 90),Z6886,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4936 u76 76),Z7751,(R u65 Z437 65)⟩,⟨Z1394,(R Z5393 u86 86),Z1394,Z1394⟩,⟨(R u44 Z2265 44),Z5861,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3327,Z7058,Z3327,Z3327⟩⟩,⟨⟨Z692,(R (R Z5022 u76 76) u102 102),Z692,Z692⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R (R Z5532 u36 36) u90 90) u100 100),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6389 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3620,Z7171,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R Z7509 u88 88),(R u65 Z117 65)⟩,⟨Z975,(R Z5158 u102 102),Z975,Z975⟩,⟨Z1940,(R Z5722 u102 102),Z1940,Z1940⟩,⟨(R Z2800 u102 102),Z6773,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z4827,Z7642,(R u15 Z305 15)⟩,⟨Z1194,(R (R Z5328 u86 86) u90 90),Z1194,Z1194⟩,⟨Z2145,(R Z5791 u102 102),Z2145,Z2145⟩,⟨(R u63 Z3127 63),Z6936,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z481,(R (R (R Z4956 u36 36) u76 76) u100 100),Z7805,Z481⟩,⟨Z1411,(R Z5416 u86 86),Z1411,Z1411⟩,⟨Z2349,Z5999,Z2349,Z2349⟩,⟨Z3417,(R Z7091 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z716,(R Z5041 u76 76),Z716,Z716⟩,⟨(R u128 Z1645 128),(R (R Z5552 u90 90) u102 102),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2544 49),Z6519,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3666,(R Z7319 u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4736 u76 76),(R Z7528 u88 88),(R Z166 u36 36)⟩,⟨(R u82 Z1011 82),Z5190,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z2029 u111 111) u119 119),Z5743,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R Z2884 u64 64),(R Z6800 u88 88),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z359,(R (R Z4865 u36 36) u100 100),Z7682,Z359⟩,⟨Z1273,(R Z5350 u86 86),Z1273,Z1273⟩,⟨Z2171,(R Z5812 u102 102),Z2171,Z2171⟩,⟨(R u128 Z3217 128),Z6974,(R u128 Z3217 128),(R u128 Z3217 128)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4977 u76 76) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5463,Z1478,Z1478⟩,⟨Z2368,Z6071,Z2368,Z2368⟩,⟨Z3501,Z7116,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z741 15),Z5058,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5598 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2596 49),Z6607,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3703,Z7387,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z7434,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R Z5104 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1892,(R Z5654 u102 102),Z1892,Z1892⟩,⟨(R Z2694 u100 100),Z6713,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z4781,(R Z7564 u88 88),(R u65 Z227 65)⟩,⟨Z1085,(R Z5234 u90 90),Z1085,Z1085⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5763 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2988,Z6846,Z2988,Z2988⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4911 u36 36) u76 76) u100 100),Z7717,(R Z402 u88 88)⟩,⟨Z1341,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1341,Z1341⟩,⟨(R u44 Z2243 44),Z5841,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u128 (R u127 Z3297 127) 128),Z7012,(R u128 (R u127 Z3297 127) 128),(R u128 (R u127 Z3297 127) 128)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5010 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1512,Z5508,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6167,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3578,Z7151,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R Z7494 u88 88),(R u65 Z68 65)⟩,⟨Z943,Z5145,Z943,Z943⟩,⟨Z1928,(R (R Z5709 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2753,Z6741,Z2753,Z2753⟩⟩,⟨⟨Z272,(R (R Z4803 u36 36) u100 100),Z7595,Z272⟩,⟨(R (R Z1181 u95 95) u119 119),Z5310,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z2130,(R (R Z5779 u36 36) u100 100),Z2130,Z2130⟩,⟨Z3071,Z6891,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4940 u76 76) u86 86),Z7757,(R u65 Z447 65)⟩,⟨Z1399,(R Z5400 u86 86),Z1399,Z1399⟩,⟨Z2295,Z5868,Z2295,Z2295⟩,⟨Z3353,Z7067,Z3353,Z3353⟩⟩,⟨⟨Z697,(R (R Z5026 u76 76) u102 102),Z697,Z697⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5538 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2525 113),Z6423,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3637,Z7304,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R Z7513 u88 88),(R u65 Z128 65)⟩,⟨Z979,(R Z5164 u102 102),Z979,Z979⟩,⟨Z1944,Z5727,Z1944,Z1944⟩,⟨(R (R Z2804 u86 86) u102 102),Z6778,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4839 u36 36) u100 100),Z7648,(R u79 Z328 79)⟩,⟨Z1198,(R (R Z5332 u86 86) u90 90),Z1198,Z1198⟩,⟨(R u44 Z2149 44),(R Z5797 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3183,(R Z6948 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z485,(R Z4962 u76 76),Z7816,Z485⟩,⟨Z1417,(R (R Z5422 u90 90) u102 102),Z1417,Z1417⟩,⟨Z2356,Z6019,Z2356,Z2356⟩,⟨Z3451,Z7096,Z3451,Z3451⟩⟩,⟨⟨Z720,(R Z5045 u76 76),Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5556 u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),Z6543,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3682,Z7340,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7537 u88 88),(R Z188 u76 76)⟩,⟨Z1023,(R Z5197 u86 86),Z1023,Z1023⟩,⟨Z2034,Z5747,Z2034,Z2034⟩,⟨(R u128 Z2902 128),Z6808,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z369,Z4876,Z7686,Z369⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5356 u86 86),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2181,(R Z5816 u102 102),Z2181,Z2181⟩,⟨Z3221,Z6980,Z3221,Z3221⟩⟩,⟨⟨Z567,(R (R Z4982 u76 76) u102 102),Z567,Z567⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z5470 u36 36) u100 100),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2375,Z6091,Z2375,Z2375⟩,⟨Z3519,Z7120,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z747 79),Z5070,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u102 102),Z5605,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2610 49),Z6627,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3727,(R Z7399 u88 88),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3742,(R Z7408 u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R (R Z5079 u86 86) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R (R Z5613 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,Z6651,Z2647,Z2647⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4749 u76 76),(R Z7548 u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z1063,(R Z5208 u90 90),Z1063,Z1063⟩,⟨Z2046,Z5752,Z2046,Z2046⟩,⟨(R u49 Z2932 49),Z6827,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z378,Z4890,Z7694,Z378⟩,⟨Z1294,(R (R Z5364 u86 86) u102 102),Z1294,Z1294⟩,⟨(R Z2186 u108 108),Z5822,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3238 63),Z6985,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4990 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1501,(R Z5480 u102 102),Z1501,Z1501⟩,⟨Z2384,Z6123,Z2384,Z2384⟩,⟨Z3536,Z7126,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,Z7442,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5112 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1911,Z1911⟩,⟨(R Z2699 u100 100),Z6720,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4789 u36 36) u86 86) u100 100),Z7571,(R u65 Z239 65)⟩,⟨Z1096,Z5264,Z1096,Z1096⟩,⟨Z2104,(R (R Z5768 u36 36) u100 100),Z2104,Z2104⟩,⟨Z2994,Z6866,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z408 1),(R Z4919 u76 76),Z7739,(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5382 u86 86) u102 102),Z1370,Z1370⟩,⟨(R u44 Z2252 44),Z5851,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3318,Z7020,Z3318,Z3318⟩⟩,⟨⟨Z676,(R (R (R Z5015 u36 36) u76 76) u100 100),Z676,Z676⟩,⟨Z1517,(R Z5518 u90 90),Z1517,Z1517⟩,⟨(R Z2478 u64 64),Z6323,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3613,Z7160,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R Z7501 u88 88),(R u1 Z89 1)⟩,⟨Z960,(R (R Z5150 u36 36) u100 100),Z960,Z960⟩,⟨Z1933,(R (R Z5715 u36 36) u100 100),Z1933,Z1933⟩,⟨Z2773,Z6764,Z2773,Z2773⟩⟩,⟨⟨(R Z295 u102 102),(R Z4813 u90 90),Z7629,(R Z295 u102 102)⟩,⟨Z1187,(R (R Z5318 u86 86) u102 102),Z1187,Z1187⟩,⟨(R u44 Z2138 44),(R (R Z5784 u36 36) u100 100),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u44 Z3091 44),(R Z6918 u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z459,(R (R Z4946 u76 76) u86 86),Z7766,Z459⟩,⟨Z1404,(R Z5407 u86 86),Z1404,Z1404⟩,⟨Z2330,Z5955,Z2330,Z2330⟩,⟨Z3375,Z7081,Z3375,Z3375⟩⟩,⟨⟨Z706,(R Z5031 u76 76),Z706,Z706⟩,⟨Z1606,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2531 113),Z6467,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3645,(R Z7310 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z147,Z3880,(R Z7519 u88 88),Z147⟩,⟨(R u82 Z998 82),Z5172,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2002,Z5735,Z2002,Z2002⟩,⟨Z2859,Z6791,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),Z4856,Z7664,(R u79 Z341 79)⟩,⟨Z1204,(R (R Z5337 u86 86) u90 90),Z1204,Z1204⟩,⟨Z2154,(R Z5802 u102 102),Z2154,Z2154⟩,⟨(R Z3199 u64 64),(R Z6956 u88 88),(R Z3199 u64 64),(R Z3199 u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4968 u76 76) u90 90),Z7842,(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5440,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2361,Z6043,Z2361,Z2361⟩,⟨Z3458,Z7108,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z728 15),(R Z5051 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5571 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),Z6563,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3691,Z7350,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,Z7416,(R u1 Z12 1)⟩,⟨(R u15 Z764 15),(R Z5087 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1812 u100 100),(R Z5624 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2671 u36 36),Z6671,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),Z4762,(R Z7553 u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5219,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2055 u36 36),(R (R (R Z5756 u36 36) u100 100) u102 102),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2965,Z6836,Z2965,Z2965⟩⟩,⟨⟨Z386,Z4899,Z7705,Z386⟩,⟨Z1301,(R Z5370 u86 86),Z1301,Z1301⟩,⟨(R u44 Z2191 44),Z5827,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R u63 Z3247 63) u64 64),Z6993,(R (R u63 Z3247 63) u64 64),(R (R u63 Z3247 63) u64 64)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5003 u76 76) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1505,Z5497,Z1505,Z1505⟩,⟨Z2393,Z6135,Z2393,Z2393⟩,⟨Z3555,Z7133,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3797,Z7451,(R u1 Z44 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5129 u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z1919 u102 102),(R Z5679 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2706 49),Z6728,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z262,(R Z4796 u86 86),Z7587,Z262⟩,⟨Z1153,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1153,Z1153⟩,⟨Z2109,(R (R Z5772 u36 36) u100 100),Z2109,Z2109⟩,⟨Z3012,Z6879,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4927 u36 36) u76 76) u100 100),Z7746,(R u1 Z423 1)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z5387 u86 86) u102 102),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u44 Z2261 44),Z5858,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3324,(R Z7054 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z689,(R (R (R Z5019 u36 36) u76 76) u100 100),Z689,Z689⟩,⟨Z1529,(R (R Z5523 u90 90) u102 102),Z1529,Z1529⟩,⟨(R u49 Z2509 49),(R Z6371 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3617,Z7168,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R Z7505 u88 88),(R u1 Z104 1)⟩,⟨(R Z967 u81 81),(R (R Z5154 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1937,(R Z5719 u102 102),Z1937,Z1937⟩,⟨Z2777,Z6768,Z2777,Z2777⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4819 u90 90),Z7639,(R (R Z299 u86 86) u102 102)⟩,⟨Z1191,(R Z5325 u86 86),Z1191,Z1191⟩,⟨Z2142,(R (R Z5788 u36 36) u100 100),Z2142,Z2142⟩,⟨Z3112,(R Z6932 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z472,(R (R Z4951 u76 76) u86 86),Z7800,Z472⟩,⟨Z1408,(R Z5413 u86 86),Z1408,Z1408⟩,⟨(R (R Z2345 u111 111) u125 125),Z5983,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3395,(R Z7087 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z712,(R Z5038 u76 76),Z712,Z712⟩,⟨(R Z1629 u64 64),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2541,Z6495,Z2541,Z2541⟩,⟨Z3661,(R Z7316 u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4693,(R Z7524 u88 88),(R Z163 u36 36)⟩,⟨Z1005,Z5179,Z1005,Z1005⟩,⟨(R (R Z2024 u111 111) u119 119),Z5740,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2878,(R Z6796 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z349,(R (R Z4862 u36 36) u100 100),Z7671,Z349⟩,⟨Z1259,(R (R Z5343 u86 86) u102 102),Z1259,Z1259⟩,⟨Z2168,(R Z5806 u102 102),Z2168,Z2168⟩,⟨(R u128 Z3214 128),Z6970,(R u128 Z3214 128),(R u128 Z3214 128)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4973 u76 76) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,Z5460,Z1452,Z1452⟩,⟨Z2365,Z6059,Z2365,Z2365⟩,⟨Z3465,Z7112,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z734 15),(R Z5055 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1735 u36 36),(R Z5581 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6595,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3697,Z7360,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7430,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z5098,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,Z5639,Z1817,Z1817⟩,⟨Z2686,Z6703,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z221 65),(R Z4770 u90 90),(R Z7561 u88 88),(R u65 Z221 65)⟩,⟨Z1079,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1079,Z1079⟩,⟨Z2076,(R (R (R Z5760 u36 36) u100 100) u102 102),Z2076,Z2076⟩,⟨Z2981,Z6842,Z2981,Z2981⟩⟩,⟨⟨Z397,(R Z4906 u76 76),Z7714,Z397⟩,⟨Z1311,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1311,Z1311⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),Z5833,(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,⟨(R u128 (R u127 Z3294 127) 128),Z6999,(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5007 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,Z5505,Z1509,Z1509⟩,⟨(R Z2399 u102 102),Z6155,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3566,Z7144,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R Z7489 u88 88),(R u65 Z65 65)⟩,⟨Z939,(R Z5139 u102 102),Z939,Z939⟩,⟨Z1925,Z5704,Z1925,Z1925⟩,⟨(R u113 Z2733 113),Z6736,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z269,Z4800,Z7591,Z269⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z5275 u36 36) u100 100),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z2116,(R (R Z5776 u36 36) u100 100),Z2116,Z2116⟩,⟨(R Z3016 u90 90),(R Z6887 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4937 u76 76) u86 86),Z7752,(R u65 Z440 65)⟩,⟨Z1395,(R Z5394 u86 86),Z1395,Z1395⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5862,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3328,Z7061,Z3328,Z3328⟩⟩,⟨⟨Z694,(R (R Z5023 u76 76) u102 102),Z694,Z694⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5533 u90 90) u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2515 49),(R Z6391 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3632,Z7172,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R Z7510 u88 88),(R u65 Z118 65)⟩,⟨Z976,(R Z5159 u102 102),Z976,Z976⟩,⟨Z1941,(R Z5723 u102 102),Z1941,Z1941⟩,⟨(R Z2801 u86 86),Z6775,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4828 u36 36) u100 100),Z7644,(R u15 Z308 15)⟩,⟨Z1195,(R (R Z5329 u86 86) u90 90),Z1195,Z1195⟩,⟨Z2146,(R Z5794 u102 102),Z2146,Z2146⟩,⟨(R u63 Z3128 63),Z6943,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z482,(R (R Z4957 u76 76) u102 102),Z7812,Z482⟩,⟨Z1412,(R Z5417 u86 86),Z1412,Z1412⟩,⟨Z2350,Z6003,Z2350,Z2350⟩,⟨Z3418,(R Z7092 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z717,(R Z5042 u76 76),Z717,Z717⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R Z5553 u90 90) u102 102),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u49 Z2546 49),Z6527,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3668,Z7322,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4737 u76 76) u90 90),(R Z7529 u88 88),(R Z167 u36 36)⟩,⟨(R u82 Z1012 82),Z5191,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨(R u128 Z2896 128),(R Z6803 u88 88),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z364,(R (R Z4866 u36 36) u100 100),Z7683,Z364⟩,⟨Z1274,(R Z5352 u86 86),Z1274,Z1274⟩,⟨Z2172,(R Z5813 u102 102),Z2172,Z2172⟩,⟨(R u128 Z3218 128),Z6975,(R u128 Z3218 128),(R u128 Z3218 128)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4978 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1481,Z1481⟩,⟨Z2369,Z6075,Z2369,Z2369⟩,⟨Z3505,Z7117,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),(R Z5059 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5599 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2597 49),Z6615,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3706,Z7392,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,Z7435,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1893,Z5656,Z1893,Z1893⟩,⟨Z2695,Z6715,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z232 65),(R Z4784 u86 86),(R Z7565 u88 88),(R u65 Z232 65)⟩,⟨Z1086,Z5236,Z1086,Z1086⟩,⟨(R Z2080 u102 102),(R (R Z5764 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2989,Z6847,Z2989,Z2989⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4912 u76 76) u102 102),Z7727,(R Z403 u88 88)⟩,⟨Z1343,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1343,Z1343⟩,⟨(R u44 Z2245 44),Z5847,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u128 (R u127 Z3298 127) 128),Z7013,(R u128 (R u127 Z3298 127) 128),(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5011 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1513,(R Z5510 u90 90),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6255,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3587,Z7155,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3827,(R Z7497 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨Z948,Z5146,Z948,Z948⟩,⟨Z1929,(R (R Z5710 u36 36) u100 100),Z1929,Z1929⟩,⟨Z2755,Z6742,Z2755,Z2755⟩⟩,⟨⟨Z273,Z4809,Z7596,Z273⟩,⟨Z1183,Z5311,Z1183,Z1183⟩,⟨Z2133,(R (R Z5780 u36 36) u100 100),Z2133,Z2133⟩,⟨Z3073,Z6893,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4941 u76 76) u86 86),Z7758,(R u65 Z449 65)⟩,⟨Z1400,(R Z5401 u86 86),Z1400,Z1400⟩,⟨Z2300,Z5869,Z2300,Z2300⟩,⟨Z3355,(R Z7068 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z702,(R (R Z5027 u76 76) u102 102),Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5539 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6435,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3639,Z7305,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R Z7514 u88 88),(R u65 Z129 65)⟩,⟨Z980,Z5165,Z980,Z980⟩,⟨Z1948,Z5730,Z1948,Z1948⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6779 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z4846,Z7649,(R u79 Z331 79)⟩,⟨Z1199,(R (R Z5333 u86 86) u90 90),Z1199,Z1199⟩,⟨(R u44 Z2150 44),(R Z5798 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3194,(R Z6949 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z492,(R Z4963 u76 76),Z7817,Z492⟩,⟨Z1425,(R Z5424 u90 90),Z1425,Z1425⟩,⟨Z2357,Z6023,Z2357,Z2357⟩,⟨Z3452,Z7097,Z3452,Z3452⟩⟩,⟨⟨Z721,(R Z5046 u76 76),Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5558 u90 90) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z6547,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3684,Z7343,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4744 u76 76),(R Z7539 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1025,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1025,Z1025⟩,⟨Z2038,Z5748,Z2038,Z2038⟩,⟨(R (R Z2908 u88 88) u119 119),Z6815,(R (R Z2908 u88 88) u119 119),(R (R Z2908 u88 88) u119 119)⟩⟩,⟨⟨Z370,Z4877,Z7687,Z370⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5359 u86 86),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2182,Z5817,Z2182,Z2182⟩,⟨Z3222,Z6981,Z3222,Z3222⟩⟩,⟨⟨(R u44 Z574 44),(R Z4984 u76 76),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z5471 u36 36) u100 100),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2377,Z6095,Z2377,Z2377⟩,⟨Z3521,Z7121,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z748 79),(R Z5073 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6631,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3729,(R Z7400 u88 88),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29921 ok29921)
